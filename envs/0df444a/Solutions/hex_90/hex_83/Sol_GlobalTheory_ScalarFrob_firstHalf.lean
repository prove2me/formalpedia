-- Prove2me | solution 1 for GlobalTheory.ScalarFrob.firstHalf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:45:47.139136+00:00
-- url     : https://prove2.me/submissions/f41bc557-5d82-4cf3-ab25-492fb820775c

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_94.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalarStatement
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_64.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstHalfLocalCohomologyVanishingOfLocalDualityT
import Theorems.hex_1a.hex_64.Thm_GlobalTheory_ScalarFrob_primary_case
import Theorems.hex_4b.hex_3e.Thm_GlobalTheory_ScalarFrob_eq_zero_of_scalar
import Theorems.hex_01.hex_16.Thm_GlobalTheory_ScalarFrob_resT_apply
import Theorems.hex_24.hex_b1.Thm_GlobalTheory_ScalarFrob_dual_of_scalar
import Theorems.hex_a8.hex_3c.Thm_GlobalTheory_ScalarFrob_natCast_eq_one
import Theorems.hex_72.hex_2c.Thm_GlobalTheory_ScalarFrob_eps_frob
import Theorems.hex_f4.hex_62.Thm_GlobalTheory_ScalarFrob_frob_scalar
import Theorems.hex_ed.hex_4e.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_Tgl_coe
import Theorems.hex_25.hex_d9.Thm_GlobalTheory_PrimeToInertia_contAction_repOn
import Theorems.hex_f0.hex_fc.Thm_GlobalTheory_PrimeToInertia_continuous_Tdual
import Theorems.hex_4d.hex_02.Thm_GlobalTheory_PrimeToInertia_continuous_Tmat
import Theorems.hex_cc.hex_78.Thm_GlobalTheory_PrimeToInertia_exists_pow_kill
import Theorems.hex_17.hex_ef.Thm_GlobalTheory_PrimeToInertia_l_mem
import Theorems.hex_d1.hex_22.Thm_GlobalTheory_PrimeToInertia_map_mem_pow
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ScalarFrob
open GlobalTheory.PrimeToInertia
namespace GlobalTheory.ScalarFrob
theorem _root_.solution : LocalFiniteness → LocalTateDuality → LocalEulerChar → TameLocal → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → FirstHalf i s := by
  intro h1 h2 h3 _ D N X bkP i s h M R P d φ φ' hM hP Λ _ _ _ _ κ hκ hκl B _ _ _ _ hB ρ hρ a v hv
  have hp := hP.1.1 _ v hv
  have hq := natCast_eq_one i hM hp.2.2.2.2.2
  obtain ⟨σ, hσ⟩ := exists_isFrob (N.plOm.2 v)
  obtain ⟨c, c0, c1, hc⟩ := frob_scalar i s bkP h hM hP hv hσ
  obtain ⟨c', c1', hc'⟩ : ∃ c' : IsLocalRing.ResidueField (X.O0 i), c' ≠ 1 ∧
      ((ρ σ : GL (Fin D.R.r) (X.O0 i)) : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i)).map (IsLocalRing.residue _) = c' • 1 := by
    rcases hρ with rfl | hρ
    · exact ⟨c, c1, by rw [Tgl_coe, ← resT_apply, hc]⟩
    · exact ⟨c⁻¹, inv_ne_one.2 c1, by rw [hρ, dual_of_scalar i s (eps_frob i hp.2.2.2.1 hq hσ) c0 hc]⟩
  have hcont : Continuous fun g => ((ρ g : GL (Fin D.R.r) (X.O0 i)) : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i)) := by
    rcases hρ with rfl | hρ
    · simp_rw [Tgl_coe]; exact continuous_Tmat i s
    · simp_rw [show ∀ g, _ = _ from hρ]; exact continuous_Tdual i s
  refine primary_case (l := X.l i) h1 h2 h3 (N.plOm.2 v) (fun h => hp.2.2.2.1 (X.twistExcludedPlaces_contains_residueChar i h)) _
    ?_ (fun m => ?_) ⟨σ, hσ.1⟩ hσ (fun m hm => ?_) (fun m hm => ?_)
  · exact (contAction_repOn (X.twistBaseCoefficientRing_isAdic i) ρ hcont κ hκ hB).comp
      (f := fun p : DecV N v × (Fin D.R.r → B) => ((p.1 : GE N), p.2)) (by fun_prop)
  · obtain ⟨n, hn⟩ := exists_pow_kill hB m
    refine ⟨n, funext fun a => ?_⟩
    have := hn _ (map_mem_pow (Λ := Λ) (Ideal.pow_mem_pow (l_mem i) n)) a
    rw [map_pow, map_natCast, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at this
    exact this
  · exact eq_zero_of_scalar Fact.out (l_mem i) ρ κ (hκl σ) c1' hc' (q := 1) Nat.cast_one m (by rw [one_smul]; exact hm)
  · exact eq_zero_of_scalar Fact.out (l_mem i) ρ κ (hκl σ) c1' hc' hq m hm
end GlobalTheory.ScalarFrob
