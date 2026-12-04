-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.Par.gpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:29.643744+00:00
-- url     : https://prove2.me/submissions/d2c34d4c-9e7d-4272-8e0b-4a08bb65ca4c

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
import Theorems.hex_ae.hex_a6.Thm_Formalism_MainNotions_Gaps_LG_bc_injective
import Theorems.hex_5f.hex_ec.Thm_Formalism_MainNotions_Gaps_LG_iwU_gpow
import Theorems.hex_d8.hex_21.Thm_Formalism_MainNotions_Gaps_LG_bc_comp
import Theorems.hex_67.hex_fb.Thm_Formalism_MainNotions_Gaps_LG_Par_U_comp
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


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
theorem _root_.solution (S : P.Splits) (g : ℕ) (hg : g.Prime) (v : HeightOneSpectrum (𝓞 F)) (hv : (g : 𝓞 F) ∈ v.asIdeal)
    (φ : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F)
    (hU : P.Uloc S v = P.iwPre v φ) (y : GL (Fin k) 𝒜) (γ : GL (Fin k) E)
    (hmem : bc ιA γ ∈ (P.U S).map (MulAut.conj y).toMonoidHom) (hfin : IsOfFinOrder γ) :
    ∃ N : ℕ, γ ^ (g ^ N) = 1 := by
  obtain ⟨n, hn, hγn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  obtain ⟨u, hu, hconj⟩ := hmem
  have hu_eq : bc ιA γ = y * u * y⁻¹ := by rw [← hconj]; rfl
  have hpow : ∀ m, bc ιA (γ ^ m) = y * u ^ m * y⁻¹ := by
    intro m; rw [map_pow, hu_eq, conj_pow]
  have hun : u ^ n = 1 := by
    have h : u ^ n = y⁻¹ * (y * u ^ n * y⁻¹) * y := by group
    rw [h, ← hpow n, hγn, map_one]; group
  set p1 : E ⊗[F] v.adicCompletion F →+* v.adicCompletion F := (RingHom.fst _ _).comp φ.toRingHom with hp1
  have hu' : bc p1 (bc (prV (E := E) v) u) ∈ iwU F k v := by
    have h := P.U_comp S u hu v
    rw [hU] at h
    exact h.2
  obtain ⟨N, hN⟩ := iwU_gpow k g hg v hv _ hu' n hn (by rw [← map_pow, ← map_pow, hun, map_one, map_one])
  refine ⟨N, ?_⟩
  have hψ : Function.Injective (bc (n := Fin k) ((p1.comp (prV (E := E) v)).comp ιA)) :=
    bc_injective _ (RingHom.injective _)
  apply hψ
  rw [bc_comp, bc_comp, hpow, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hN, mul_one, ← map_mul,
    ← map_mul, mul_inv_cancel, map_one, map_one, map_one]
end Formalism.MainNotions.Gaps.LG.Par
