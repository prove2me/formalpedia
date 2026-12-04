-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.fm_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:07:03.835252+00:00
-- url     : https://prove2.me/submissions/6d820763-0880-476e-b64c-11f36934a244

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Theorems.hex_99.hex_80.Thm_Formalism_MainNotions_Gaps_LG_fm_card_residue
import Theorems.hex_48.hex_92.Thm_Formalism_MainNotions_Gaps_LG_card_residue_of_uniformizer_valuation
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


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
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {k : ℕ} (P : Par F E k)
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution (hk : 0 < k) (hJ : P.J = 1) (pzc : 𝓞 E) (hc : (pzc : E) = P.σ (P.pz : E))
    (hpz : (P.pz : E) * P.σ (P.pz : E) = (P.T : E)) (hT : P.T ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (s : SplitCore P.σ v)
    (hval : Valued.v ((P.T : ℕ) : v.adicCompletion F) = WithZero.exp (-1 : ℤ))
    (hcard : Nat.card (𝓞 F ⧸ v.asIdeal) = P.T) : Nat.card (P.fM v) = P.T := by
  have hz : (P.pz : E) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hpz
    exact hT (by exact_mod_cast hpz.symm)
  have hsw : s.φ ((P.σ (P.pz : E)) ⊗ₜ[F] (1 : v.adicCompletion F)) =
      ((s.φ ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F))).2, (s.φ ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F))).1) :=
    s.sig ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F))
  have e1 : ((P.T : ℕ) : E) ⊗ₜ[F] (1 : v.adicCompletion F) = ((P.T : ℕ) : E ⊗[F] v.adicCompletion F) :=
    map_natCast (inclE (F := F) (E := E) (v.adicCompletion F)) P.T
  have e2 : (1 : E) ⊗ₜ[F] ((P.T : ℕ) : v.adicCompletion F) = ((P.T : ℕ) : E ⊗[F] v.adicCompletion F) :=
    map_natCast (Algebra.TensorProduct.includeRight : v.adicCompletion F →ₐ[F] E ⊗[F] v.adicCompletion F) P.T
  have hprod : (s.φ ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F))).1 *
      (s.φ ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F))).2 = ((P.T : ℕ) : v.adicCompletion F) := by
    have h0 : ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F)) * ((P.σ (P.pz : E)) ⊗ₜ[F] (1 : v.adicCompletion F)) =
        (1 : E) ⊗ₜ[F] ((P.T : ℕ) : v.adicCompletion F) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, hpz, mul_one, e1, e2]
    have h := congrArg s.φ h0
    rw [map_mul, hsw, s.alg] at h
    exact congrArg Prod.fst h
  have hint := (s.int _).1 (P.pzV v).2
  have hv1 : Valued.v (s.φ ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F))).1 ≤ 1 := hint.1
  have hv2 : Valued.v (s.φ ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F))).2 ≤ 1 := hint.2
  have hvp := congrArg Valued.v hprod
  rw [map_mul, hval] at hvp
  rw [← hcard, ← fm_card_residue v]
  by_cases h : Valued.v (s.φ ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F))).1 = 1
  · rw [h, one_mul] at hvp
    exact card_residue_of_uniformizer_valuation P hk hJ pzc hc hz v (fm_swap s) hvp h
  · have h1 := (Examples₂.wz_lt_one_iff _).1 (lt_of_le_of_ne hv1 h)
    have h2 : Valued.v (s.φ ((P.pz : E) ⊗ₜ[F] (1 : v.adicCompletion F))).2 = 1 := by
      by_contra h2
      have h2' := (Examples₂.wz_lt_one_iff _).1 (lt_of_le_of_ne hv2 h2)
      have : WithZero.exp (-1 : ℤ) ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-1 : ℤ) := by
        calc WithZero.exp (-1 : ℤ) = _ := hvp.symm
          _ ≤ _ := mul_le_mul' h1 h2'
      rw [← WithZero.exp_add, WithZero.exp_le_exp] at this
      omega
    rw [h2, mul_one] at hvp
    exact card_residue_of_uniformizer_valuation P hk hJ pzc hc hz v s hvp h2
end Formalism.MainNotions.Gaps.LG
