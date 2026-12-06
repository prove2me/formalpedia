-- Prove2me | solution 1 for GlobalTheory.SplitIndexLocal.latIndex_split_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T23:25:09.448125+00:00
-- url     : https://prove2.me/submissions/4e19eaec-b14c-4471-9884-81b5d9ac468c

import Mathlib
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMulInv
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeIndexSplitPlaceEqProductLocal
import Theorems.hex_97.hex_ec.Thm_GlobalTheory_SplitIndexLocal_relIndex_eq_mul_of
import Theorems.hex_0f.hex_86.Thm_GlobalTheory_SplitIndexLocal_mem_std
import Theorems.hex_fe.hex_8e.Thm_GlobalTheory_SplitIndexLocal_final_iff
import Theorems.hex_ca.hex_2d.Thm_GlobalTheory_SplitIndexLocal_finV_apply
import Theorems.hex_59.hex_a4.Thm_GlobalTheory_SplitIndexLocal_finV_surj
import Theorems.hex_8a.hex_fd.Thm_GlobalTheory_SplitIndexLocal_coords_int
import Theorems.hex_0e.hex_19.Thm_GlobalTheory_SplitIndexLocal_coords_surj
import Theorems.hex_2b.hex_69.Thm_GlobalTheory_SplitIndexLocal_coordA_move
import Theorems.hex_36.hex_eb.Thm_GlobalTheory_SplitIndexLocal_coordB_move
import Theorems.hex_ff.hex_e8.Thm_GlobalTheory_SplitIndexLocal_mem_iff_coords
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e7.hex_5d.Thm_GlobalTheory_AdelicLatMove_gram_mul_inv
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_bc.hex_89.Thm_GlobalTheory_OrientedAdjoint_gram_mul_inv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_4c.hex_c7.Thm_GlobalTheory_SplitHecke_Stab_finMat_eq
import Theorems.hex_b5.hex_5e.Thm_GlobalTheory_SplitHecke_Stab_finMat_mul_inv
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_SplitHecke_Stab_suppAt_inv
import Theorems.hex_eb.hex_73.Thm_GlobalTheory_T_conj_mem_completedLattice_iff_dual_splitPlace
import Theorems.hex_d6.hex_03.Thm_P2M_Formalism_DivisionValues_FinitelyNonzeroLinear_map_mulVec__22fb7428e0b1
import Theorems.hex_32.hex_ba.Thm_P2M_GlobalTheory_SplitHecke_Stab_map_mulVec__e63c6abca243


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke GlobalTheory.RawLift
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SplitIndexLocal
open GlobalTheory.SplitHecke.Stab
open GlobalTheory.AdelicLatMove (mt_mul mt_one gram_mul_inv)
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v} {W : HSp D}
  {β : GL (Fin W.rank) (Fv D.host.F v)}
namespace GlobalTheory.SplitIndexLocal
theorem _root_.solution : ∀ {D : D7} (e : AE D) (v : HeightOneSpectrum (𝓞 D.host.F)) (π : AE D →+* Fv D.host.F v), IsSplitIdem D e → Chart e v π → ∀ (W : HSp D) (β : GL (Fin W.rank) (Fv D.host.F v)), Frame W e π β → ∀ g : GA D W, SuppAt e W g → latIndex W g = ((Submodule.span (Ov D v) (Set.range (Pi.basisFun (Fv D.host.F v) (Fin W.rank)))).map ((((rho W π β g : GL (Fin W.rank) (Fv D.host.F v)) : Matrix (Fin W.rank) (Fin W.rank) (Fv D.host.F v)).mulVecLin).restrictScalars (Ov D v))).toAddSubgroup.relIndex (Submodule.span (Ov D v) (Set.range (Pi.basisFun (Fv D.host.F v) (Fin W.rank)))).toAddSubgroup * ((Submodule.span (Ov D v) (Set.range (Pi.basisFun (Fv D.host.F v) (Fin W.rank)))).map ((((rho W π β g⁻¹ : GL (Fin W.rank) (Fv D.host.F v)) : Matrix (Fin W.rank) (Fin W.rank) (Fv D.host.F v))ᵀ.mulVecLin).restrictScalars (Ov D v))).toAddSubgroup.relIndex (Submodule.span (Ov D v) (Set.range (Pi.basisFun (Fv D.host.F v) (Fin W.rank)))).toAddSubgroup := by
  intro D e v π he hπ W β hβ g hg
  have hd := GlobalTheory.T.conj_mem_completedLattice_iff_dual_splitPlace e v π he hπ W β hβ
  have h0 : latIndex W g = (((LamHat W).map (finMat D.sp.cm.sig W.gram g).mulVecLin.toAddMonoidHom).comap
      (finV D W.rank)).relIndex ((LamHat W).comap (finV D W.rank)) := by
    unfold latIndex
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective (finV_surj (D := D) W.rank)]
  have hgg : (rho W π β g).1 * (rho W π β g⁻¹).1 = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  rw [h0]
  refine relIndex_eq_mul_of _ _ _ _ _ _ (coordA π β) (coordB W π β) ?_ ?_ ?_
  · intro y hy
    obtain ⟨h1, h2⟩ := coords_int he hβ hd hy
    exact ⟨(mem_std _).2 h1, (mem_std _).2 h2⟩
  · intro a ha b hb
    obtain ⟨y, hy, h1, h2⟩ := coords_surj he hπ hβ hd a b ((mem_std _).1 ha) ((mem_std _).1 hb)
    exact ⟨y, hy, h1, h2⟩
  · intro y hy
    have hy' : finV D W.rank y ∈ LamHat W := hy
    have hstep : finV D W.rank y ∈ (LamHat W).map (finMat D.sp.cm.sig W.gram g).mulVecLin.toAddMonoidHom ↔
        finV D W.rank (mt W g⁻¹ *ᵥ y) ∈ LamHat W := by
      have hfv : finV D W.rank (mt W g⁻¹ *ᵥ y) = finMat D.sp.cm.sig W.gram g⁻¹ *ᵥ finV D W.rank y := by
        rw [finV_apply, finV_apply, finMat_eq, map_mulVec']
      rw [hfv]
      constructor
      · rintro ⟨z, hz, hzy⟩
        change finMat D.sp.cm.sig W.gram g *ᵥ z = _ at hzy
        rw [← hzy]
        have := finMat_mul_inv g⁻¹ z
        rw [inv_inv] at this
        rw [this]
        exact hz
      · intro h
        exact ⟨_, h, finMat_mul_inv g _⟩
    refine AddSubgroup.mem_comap.trans (hstep.trans ((mem_iff_coords he hβ hd (suppAt_inv hg) hy').trans ?_))
    have hA : coordA π β (mt W g⁻¹ *ᵥ y) = (rho W π β g⁻¹).1 *ᵥ coordA π β y := coordA_move g⁻¹ y
    have hB : coordB W π β (mt W g⁻¹ *ᵥ y) = coordB W π β y ᵥ* (rho W π β g).1 := by rw [coordB_move, inv_inv]
    exact final_iff _ _ hgg _ _ _ _ hA hB
end GlobalTheory.SplitIndexLocal
