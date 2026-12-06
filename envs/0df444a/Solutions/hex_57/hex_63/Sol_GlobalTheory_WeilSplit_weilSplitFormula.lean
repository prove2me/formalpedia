-- Prove2me | solution 1 for GlobalTheory.WeilSplit.weilSplitFormula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:01:38.704142+00:00
-- url     : https://prove2.me/submissions/45d2e4f8-cfe4-4911-b211-5870543a7644

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Theorems.hex_04.hex_be.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitSumStabLattice_factor_eq
import Theorems.hex_0f.hex_3b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitSumStabLattice_pullPt_eq_actO
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_eq
import Theorems.hex_cc.hex_2d.Thm_GlobalTheory_PlaceModelSum_mul_sum_orth
import Theorems.hex_35.hex_43.Thm_GlobalTheory_SchrodSubst_om_placeModel
import Theorems.hex_a4.hex_2c.Thm_GlobalTheory_WeilSplit_actO_mem_of_stab
import Theorems.hex_9a.hex_c6.Thm_GlobalTheory_WeilSplit_exists_orth
import Theorems.hex_e3.hex_3e.Thm_GlobalTheory_WeilSplit_om_latVac_sum
import Theorems.hex_85.hex_23.Thm_GlobalTheory_WeilSplit_stabLat_inv
import Theorems.hex_28.hex_14.Thm_GlobalTheory_WeilSplit_stable_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {D : D7}
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {b : AE D} (hb : b * b = b) (hc : cA D b = b)
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice.WeilSplitFormula D := by
  intro D ψ θ S T χS χT om hW sS sT ΛS ΛT hS hT f₀ hf e he
  obtain ⟨ho, hec⟩ := exists_orth he
  have key : ∀ a, GlobalTheory.PlaceModelSum.IsOrthSum a → ∀ Tm,
      IsPlaceModel ψ (symplO S T) (heisO ψ S T) a (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm →
      GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice.LinearLaw S T χS χT om ΛS ΛT e a Tm := by
    intro a ha Tm hTm g h hg hh sg sh x y hx hy Φ hΦ
    have hL := stable_iff.2 ⟨actO_mem_of_stab sg sh, actO_mem_of_stab (stabLat_inv sg) (stabLat_inv sh)⟩
    obtain ⟨ι, P, es, h1, h2, rfl⟩ := ho
    have h3 : ∀ i ∈ P, ∀ j ∈ P, es i * cA D (es j) = 0 := fun i hi j hj => by
      rw [← GlobalTheory.PlaceModelSum.mul_sum_orth h1 h2 hi, ← GlobalTheory.PlaceModelSum.mul_sum_orth h1 h2 hj, RingHom.map_mul,
        mul_mul_mul_comm, hec, mul_zero]
    have h0 := om_latVac_sum hW hS hT hf.2.theta hf.2.lat es P h1 h2 h3 g h hg hh hL x y hx hy
    rw [GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice.factor_eq]
    simp only [GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice.pullPt_eq_actO]
    exact GlobalTheory.SchrodSubst.om_placeModel D ψ S T χS χT om ΛS ΛT a f₀ Tm hW hS hT ha.idem ha.infPart_eq hf.2.theta hTm
      g h _ hL h0 Φ hΦ
  exact ⟨key e ho, key _ ho.conj⟩
