-- Prove2me | solution 1 for GlobalTheory.RegSch.Inhab.isSelfDualAt_sumLattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:54.941658+00:00
-- url     : https://prove2.me/submissions/cda60d32-cfe6-4d21-99e5-397d765a8342

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_8e.hex_ec.Thm_GlobalTheory_AdelicU_SelfDual_forall_isSelfDualAt_iff
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_d8.hex_18.Thm_GlobalTheory_RegSch_Inhab_decomp
import Theorems.hex_54.hex_ac.Thm_GlobalTheory_RegSch_Inhab_e_mem
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_RegSch_Inhab_hE_eq
import Theorems.hex_57.hex_ce.Thm_GlobalTheory_RegSch_Inhab_hE_mulVec
import Theorems.hex_c1.hex_dc.Thm_GlobalTheory_RegSch_Inhab_isLattice_sumLattice
import Theorems.hex_c8.hex_02.Thm_GlobalTheory_RegSch_Inhab_mem_std_iff
import Theorems.hex_53.hex_64.Thm_P2M_GlobalTheory_RegSch_Inhab_e__mem_9f648e93437e
import Theorems.hex_f0.hex_2e.Thm_P2M_GlobalTheory_RegSch_Inhab_hE_i__43e89c156fb9
import Theorems.hex_44.hex_6b.Thm_P2M_GlobalTheory_RegSch_Inhab_i__mem_c2b7307b2af2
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
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
variable {L' : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)}
theorem solution (hL : Submodule.IsLattice D.host.E L')
    (hd : ∀ v, IsSelfDualAt D.sp.cm.sig T'.gram L' v) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    IsSelfDualAt D.sp.cm.sig T.gram (sumLattice d L') v := by
  have h' := (SelfDual.forall_isSelfDualAt_iff (AutFunCounterexample.gram_det_ne T') hL).1 hd
  refine (SelfDual.forall_isSelfDualAt_iff (AutFunCounterexample.gram_det_ne T) (isLattice_sumLattice d hL)).2 (fun y => ?_) v
  constructor
  · intro hy x hx
    have e : hE D.sp.cm.sig T.gram x y = hE D.sp.cm.sig T.gram (d.e *ᵥ (d.qX *ᵥ x)) y +
        hE D.sp.cm.sig T.gram (d.i₀ *ᵥ (d.q0 *ᵥ x)) y + hE D.sp.cm.sig T.gram (d.e' *ᵥ (d.qY *ᵥ x)) y := by
      simp only [hE_eq]
      rw [← add_dotProduct, ← add_dotProduct, ← star_add, ← star_add, ← decomp d x]
    rw [e, hE_i₀, hE_mulVec _ d.e, hE_mulVec _ d.e']
    exact add_mem (add_mem ((mem_std_iff _).1 hy.2.2 _ hx.1) ((h' _).1 hy.2.1 _ hx.2.1)) ((mem_std_iff _).1 hy.1 _ hx.2.2)
  · intro h
    refine ⟨(mem_std_iff _).2 fun x hx => ?_, (h' _).2 fun x hx => ?_, (mem_std_iff _).2 fun x hx => ?_⟩
    · have := h _ (e'_mem d hx)
      rwa [hE_mulVec] at this
    · have := h _ (i₀_mem d hx)
      rwa [hE_i₀] at this
    · have := h _ (e_mem d hx)
      rwa [hE_mulVec] at this
