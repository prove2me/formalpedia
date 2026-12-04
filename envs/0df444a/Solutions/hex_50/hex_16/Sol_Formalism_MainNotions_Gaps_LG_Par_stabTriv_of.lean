-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.Par.stabTriv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:38:56.829395+00:00
-- url     : https://prove2.me/submissions/968a0010-e6eb-4765-99d3-fc479740e39a

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
import Definitions.hex_58.hex_5d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralRed
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ec.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapStab
import Theorems.hex_96.hex_34.Thm_Formalism_MainNotions_Gaps_LG_exists_place
import Theorems.hex_24.hex_c7.Thm_Formalism_MainNotions_Gaps_LG_Par_finOrder
import Theorems.hex_5d.hex_20.Thm_Formalism_MainNotions_Gaps_LG_Par_gpow
import Theorems.hex_c9.hex_e8.Thm_Formalism_MainNotions_Gaps_LG_not_both
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
open Formalism.MainNotions.Gaps.LG.Par
variable {k : ℕ} (P : Par F E k)
namespace Formalism.MainNotions.Gaps.LG.Par
theorem _root_.solution (hτ : ∀ τ : E →+* ℂ, τ.comp (P.σ : E →+* E) = (starRingEnd ℂ).comp τ)
    (hH : IsHerm (P.σ : E →+* E) P.J) (hdet : IsUnit P.J.det) (hdef : IsTotDef P.σ P.J)
    (hIw : P.IwLe) (c₁ : 𝓞 F) (hc₁ : c₁ ≠ 0)
    (hc : ∀ j, (Pi.single j (algebraMap (𝓞 F) E c₁) : Fin k → E) ∈ P.Lb)
    (hInt : ∀ x ∈ P.Lb, ∀ i, x i ∈ intOE E)
    (hg : ∀ i, (P.gp i).Prime) (hne : P.gp 0 ≠ P.gp 1) (hT : ∀ i, Nat.Coprime P.T (P.gp i)) :
    P.StabTriv := by
  intro S y hy γ hγ hmem
  have hfin := P.finOrder hτ hH hdet hdef hIw c₁ hc₁ hc hInt S y hy γ hγ hmem
  obtain ⟨v0, hv0⟩ := exists_place F (P.gp 0) (hg 0)
  obtain ⟨v1, hv1⟩ := exists_place F (P.gp 1) (hg 1)
  have hU0 : P.Uloc S v0 = P.iwPre v0 (S 0 v0 hv0).φ := by
    unfold Uloc
    rw [if_neg (fun h => not_both v0 _ _ (hT 0) h hv0), dif_pos hv0]
  have hU1 : P.Uloc S v1 = P.iwPre v1 (S 1 v1 hv1).φ := by
    unfold Uloc
    rw [if_neg (fun h => not_both v1 _ _ (hT 1) h hv1),
      dif_neg (fun h => not_both v1 _ _ ((Nat.coprime_primes (hg 0) (hg 1)).2 hne) h hv1), dif_pos hv1]
  obtain ⟨N0, hN0⟩ := P.gpow S _ (hg 0) v0 hv0 _ hU0 y γ hmem hfin
  obtain ⟨N1, hN1⟩ := P.gpow S _ (hg 1) v1 hv1 _ hU1 y γ hmem hfin
  have d0 : orderOf γ ∣ P.gp 0 ^ N0 := orderOf_dvd_of_pow_eq_one hN0
  have d1 : orderOf γ ∣ P.gp 1 ^ N1 := orderOf_dvd_of_pow_eq_one hN1
  have hcop : Nat.Coprime (P.gp 0 ^ N0) (P.gp 1 ^ N1) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (hg 0) (hg 1)).mpr hne)
  have : orderOf γ = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd d0 d1)
  exact orderOf_eq_one_iff.mp this
end Formalism.MainNotions.Gaps.LG.Par
