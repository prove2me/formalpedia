-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.lattice_span_normal_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:49:56.458358+00:00
-- url     : https://prove2.me/submissions/e9009b21-efa1-4068-bc18-3b56cc434977

import Definitions.hex_2d.hex_cf.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_FinalOf
import Definitions.hex_8a.hex_0d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_XShape
import Definitions.hex_1e.hex_8e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_BranchingSourceIdentity
import Definitions.hex_53.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_FrameEdgeIdentityHolds
import Definitions.hex_28.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_TransposedFrameImageBlockwiseHolds
import Definitions.hex_8a.hex_5e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SubDRenameHvE
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange
import Definitions.hex_27.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_LatticeShapeMiddleHolds
import Theorems.hex_f5.hex_c3.Thm_Formalism_GradedWeylDivisibility_bidetMem
import Theorems.hex_68.hex_af.Thm_Formalism_GradedWeylDivisibility_standardMonomialSpanDomain
import Theorems.hex_1f.hex_99.Thm_Formalism_L2_G_Pend_cMu_toNat
import Theorems.hex_35.hex_41.Thm_Formalism_L2_G_Pend_delF_apply
import Theorems.hex_5c.hex_16.Thm_Formalism_L2_G_Pend_odd_block
import Theorems.hex_d0.hex_fc.Thm_Formalism_L2_G_Pend_polDel_prod
import Theorems.hex_4c.hex_9c.Thm_Formalism_L2_G_Pend_sum_colHt
import Theorems.hex_d4.hex_2c.Thm_Formalism_L2_PairingIndexBounds_Ent_XAAux_NJ_pos
import Theorems.hex_cb.hex_34.Thm_Formalism_L2_PairingIndexBounds_Ent_XAAux_hvE_congr
import Theorems.hex_e1.hex_b3.Thm_Formalism_L2_PairingIndexBounds_Ent_XAAux_hvE_dy
import Theorems.hex_4e.hex_36.Thm_Formalism_L2_PairingIndexBounds_Ent_XAAux_map_bidet
import Theorems.hex_89.hex_75.Thm_Formalism_L2_PairingIndexBounds_Ent_XAAux_pairD_mem
import Theorems.hex_b8.hex_c3.Thm_Formalism_L2_PairingIndexBounds_Ent_XAAux_rename_hvO
import Theorems.hex_02.hex_0a.Thm_Formalism_L2_PairingIndexBounds_Ent_XAAux_subD_rename_hvE
import Theorems.hex_b1.hex_ab.Thm_Formalism_L2_PairingIndexBounds_Ent_XAAux_tgtN_mem
import Theorems.hex_c7.hex_89.Thm_Formalism_L2_PairingIndexBounds_Ent_colH_le
import Theorems.hex_14.hex_53.Thm_Formalism_L2_PairingIndexBounds_Ent_frame_change_compatibility_holds
import Theorems.hex_3f.hex_46.Thm_Formalism_L2_PairingIndexBounds_Ent_frame_shape_identity_holds
import Theorems.hex_22.hex_79.Thm_Formalism_L2_PairingIndexBounds_Ent_highest_vector_full_holds
import Theorems.hex_68.hex_c0.Thm_Formalism_L2_PairingIndexBounds_Ent_prod_span
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Mat
variable {R : Type*} [CommRing R]
theorem map_catM {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ} (l : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (x : Fin n → ℕ → R) : (catM l A x).map f = catM l (A.map f) (fun a i => f (x a i)) := by
  ext a t
  simp only [Matrix.map_apply, catM]
  split_ifs <;> rfl
end Mat
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Hv
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem idxJ_idxI (j : ℕ) (x : YI X j) : idxJ X j (idxI X j x) = x := by
  cases j <;> rfl
end Hv
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem subD_X (j : ℕ) (x : Σ v : Fin (X.Fl.Pj j).nV,
    Fin ((X.Fl.Pj j).n' v) × (Fin ((X.Fl.Pj j).m + 1) × Fin ((X.Fl.Pj j).m + 1))) :
    subD X Kc j (MvPolynomial.X x) =
      ySub X Kc j (idxJ X j x).1 (idxJ X j x).2.1 (idxJ X j x).2.2.1 (idxJ X j x).2.2.2 := by
  unfold subD
  rw [MvPolynomial.aeval_X]
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Hv
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem subD_yL (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    (yL X j v s).map (subD X Kc j) = ySub X Kc j v s := by
  ext a t
  simp only [Matrix.map_apply, yL]
  rw [subD_X, idxJ_idxI]
end Hv
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem ySub_odd (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (h : IsOddPos s) :
    ySub X Kc j v s = (YtMat X Kc j v s).adjugate := by
  simp only [ySub, if_pos h]
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Hv
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem subD_hvOdd (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (hs : IsOddPos s)
    (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) (c : ℕ) (h : Fin c → ℕ) :
    subD X Kc j (hvOdd X j v s x c h) =
      ∏ k, (catM (h k) (YtMat X Kc j v s).adjugate fun a i => algebraMap X.G.Kf (DA X Kc j) (x a i)).det := by
  unfold hvOdd
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [AlgHom.map_det]
  congr 1
  have := map_catM (subD X Kc j : (X.Pj j).Xsp →+* DA X Kc j) (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)
  rw [show (subD X Kc j).mapMatrix (catM (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)) =
    (catM (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)).map (subD X Kc j : (X.Pj j).Xsp →+* DA X Kc j) from rfl,
    this]
  congr 1
  · exact (subD_yL X Kc j v s).trans (ySub_odd X Kc j v s hs)
  · funext a i
    exact (subD X Kc j).commutes (x a i)
end Hv
end Formalism.L2.G.Pend
end
end
section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Hv
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem polDel_hv (j : ℕ) (x : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf)
    (c : ∀ v : X.Pl, Fin (X.G.P.n' v) → ℕ) (h : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)), Fin (c v s) → ℕ)
    (Ge : ∀ v : X.Pl, Fin (X.G.P.n' v) → (X.Pj j).Xsp)
    (hh : ∀ v s, IsOddPos s → ∀ k, h v s k ≤ NN X.G.P.m X.t j)
    (hc : ∀ v s, IsOddPos s → (c v s : ℤ) = cMu X j v s)
    (hs : ∀ v s, IsOddPos s → ((∑ k, h v s k : ℕ) : ℤ) = szMu X j v s) :
    polDel X Kc j (∏ v, ∏ s, if IsOddPos s then hvOdd X j v s (x v s) (c v s) (h v s) else Ge v s) =
      ∏ v, ∏ s, if IsOddPos s then hvOdd' X Kc j v s (x v s) (c v s) (h v s)
        else subD X Kc j (Ge v s) * (dyMat X Kc j v s).det ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat := by
  apply polDel_prod
  intro v s
  unfold numB denB
  by_cases ho : IsOddPos s
  · rw [if_pos ho, if_pos ho, if_pos ho, if_pos ho, subD_hvOdd X Kc j v s ho]
    exact odd_block X Kc j v s _ (c v s) (h v s) (hh v s ho) (hc v s ho) (hs v s ho)
  · rw [if_neg ho, if_neg ho, if_neg ho, if_neg ho, one_mul]
end Hv
end Formalism.L2.G.Pend
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
theorem xA_of (hS : XShape) : XA := by
  intro p _ X Kc _ _ j x
  have key := polDel_hv X Kc j (fun v s => x ⟨v, s⟩) (fun v s => cX X j ⟨v, s⟩)
    (fun v s k => colH (muX X j (NJ X j) ⟨v, s⟩) k.val)
    (fun v s => rename (emX X j ⟨v, s⟩) (srcN X j ⟨v, s⟩ (x ⟨v, s⟩)))
    (fun v s _ k => colH_le _ _) (fun v s _ => cMu_toNat X v j s)
    (fun v s _ => by
      rw [← sum_colHt X v j s]
      congr 1
      exact Finset.sum_congr rfl fun k _ => (hS p X j ⟨v, s⟩).2.2.2.2.1 k.val)
  rw [Fintype.prod_sigma, Fintype.prod_sigma]
  have h1 : (∏ v, ∏ s, rename (emX X j ⟨v, s⟩) (srcN X j ⟨v, s⟩ (x ⟨v, s⟩))) =
      ∏ v, ∏ s, if IsOddPos s then hvOdd X j v s (x ⟨v, s⟩) (cX X j ⟨v, s⟩) (fun k => colH (muX X j (NJ X j) ⟨v, s⟩) k.val)
        else rename (emX X j ⟨v, s⟩) (srcN X j ⟨v, s⟩ (x ⟨v, s⟩)) := by
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun s _ => ?_
    split_ifs with ho
    · unfold srcN
      rw [if_pos ho]
      exact XAAux.rename_hvO X j ⟨v, s⟩ _ _ _
    · rfl
  rw [h1, key]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun s _ => ?_
  obtain ⟨-, -, hanti, hle, hc1, hc2, he1, he2, -, -⟩ := hS p X j ⟨v, s⟩
  unfold tgtD
  split_ifs with ho
  · unfold hvOdd' hvO
    refine Finset.prod_congr rfl fun k _ => ?_
    beta_reduce
    rw [hc1, hc2]
  · have hf := highest_vector_full_holds (DA X Kc j) (NJ X j) (muX X j (NJ X j) ⟨v, s⟩) (hanti _) (cX X j ⟨v, s⟩) (eX X j ⟨v, s⟩)
      (hle _) he1 he2 (XAAux.NJ_pos X j) (fun a i => algebraMap X.G.Kf (DA X Kc j) (x ⟨v, s⟩ a i)) (dyMat X Kc j v s)
    have hnu : nuS X j ⟨v, s⟩ = fun t => muX X j (NJ X j) ⟨v, s⟩ t - eX X j ⟨v, s⟩ := if_neg ho
    have hdet : (Matrix.of fun a i : Fin (NJ X j) => algebraMap X.G.Kf (DA X Kc j) (x ⟨v, s⟩ a i.val)).det =
        algebraMap X.G.Kf (DA X Kc j) (Matrix.of fun a i : Fin (NJ X j) => x ⟨v, s⟩ a i.val).det := by
      rw [RingHom.map_det]
      rfl
    have h2 : hvE (xd X Kc j v s (x ⟨v, s⟩)) (yMat X Kc j v s) (cX X j ⟨v, s⟩)
        (fun k => colH (muX X j (NJ X (j + 1)) ⟨v, s⟩) k.val) (fun k => colH_le _ k.val) =
        hvE (fun a i => algebraMap X.G.Kf (DA X Kc j) (x ⟨v, s⟩ a i)) (dyMat X Kc j v s) (cX X j ⟨v, s⟩)
          (fun k => colH (muX X j (NJ X j) ⟨v, s⟩) k.val) (fun k => colH_le _ k.val) := by
      rw [XAAux.hvE_dy X Kc j ⟨v, s⟩ _ _ _ _ (fun k => (colH_le _ k.val).trans (NN_le X j))]
      exact XAAux.hvE_congr _ _ _ _ _ _ _ (funext fun k => by rw [hc1, hc2])
    show _ = hvE (xd X Kc j v s (x ⟨v, s⟩)) (yMat X Kc j v s) (cX X j ⟨v, s⟩)
        (fun k => colH (muX X j (NJ X (j + 1)) ⟨v, s⟩) k.val) (fun k => colH_le _ k.val)
    rw [h2, hf, hdet]
    unfold srcN
    rw [if_neg ho, map_mul, map_mul, rename_C, XAAux.subD_rename_hvE X Kc j ⟨v, s⟩ ho,
      show subD X Kc j (C ((Matrix.of fun a i : Fin (NJ X j) => x ⟨v, s⟩ a i.val).det ^ eX X j ⟨v, s⟩)) =
        algebraMap X.G.Kf (DA X Kc j) ((Matrix.of fun a i : Fin (NJ X j) => x ⟨v, s⟩ a i.val).det ^ eX X j ⟨v, s⟩) from
        (subD X Kc j).commutes _, map_pow, mul_pow,
      XAAux.hvE_congr _ _ _ (fun k => colH (nuS X j ⟨v, s⟩) k.val)
        (fun k => colH (fun t => muX X j (NJ X j) ⟨v, s⟩ t - eX X j ⟨v, s⟩) k.val) _ (fun k => colH_le _ k.val) (by rw [hnu])]
    show _ * _ * (dyMat X Kc j v s).det ^ eX X j ⟨v, s⟩ = _
    ring
end Formalism.L2.PairingIndexBounds.Ent
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
theorem xSpanN_of (hS : XShape) : XSpanN := by
  intro p _ X Kc _ _ _ j x f
  classical
  rw [delF_apply, xA_of hS p X Kc j x]
  refine XAAux.pairD_mem X Kc j _ _ (fun d0 => ?_) f
  rw [map_prod]
  simp only [frame_change_compatibility_holds p X Kc j]
  refine prod_span (R := Kc) (fun b : BX X => {y : XspC (X.Pj (j + 1)) Kc |
      ∃ (K : ℕ) (sz : Fin K → ℕ) (hsz : ∀ k, sz k ≤ NJ X (j + 1)) (I : ∀ k, Fin (sz k) → Fin (NJ X (j + 1))),
        shapeDeg sz = nuT X j b ∧ y = rename (emX X (j + 1) b) (bideterminant Kc sz hsz I)}) _ (fun g hg => ?_) _ (fun b => ?_)
  · choose K sz hsz I hsh hgb using hg
    refine Submodule.subset_span ⟨fun b => bideterminant X.G.Kf (sz b) (hsz b) (I b), fun b => ?_, ?_⟩
    · rw [← hsh b]
      exact bidetMem X.G.Kf _ _ _ _ _ _
    · rw [map_prod]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [hgb b, map_rename, XAAux.map_bidet]
  · have h1 := XAAux.tgtN_mem X Kc j hS b
      (mulC (dM X Kc j b d0).transpose fun a i => algebraMap X.G.Kf Kc (x b a i))
    rw [standardMonomialSpanDomain Kc] at h1
    have h2 := Submodule.mem_map_of_mem (f := (rename (emX X (j + 1) b) :
      MvPolynomial (Fin (NJ X (j + 1)) × Fin (NJ X (j + 1))) Kc →ₐ[Kc] XspC (X.Pj (j + 1)) Kc).toLinearMap) h1
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨q, ⟨K, sz, hsz, I, hsh, rfl⟩, rfl⟩
    exact ⟨K, sz, hsz, I, hsh, rfl⟩
end Formalism.L2.PairingIndexBounds.Ent
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
theorem solution : XSpanN := by
  exact xSpanN_of frame_shape_identity_holds
