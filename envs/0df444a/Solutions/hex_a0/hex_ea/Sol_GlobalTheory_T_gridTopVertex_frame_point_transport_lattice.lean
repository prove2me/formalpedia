-- Prove2me | solution 1 for GlobalTheory.T.gridTopVertex_frame_point_transport_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:11:39.681+00:00
-- url     : https://prove2.me/submissions/d9aa976a-2b23-46ea-bff4-595f0a422cb7

import Mathlib
import Definitions.hex_1e.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLattice
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_08.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridTopVertexFramePointTransportLatticeStatement
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Theorems.hex_c3.hex_23.Thm_GlobalTheory_AutFunCounterexample_cT_cT
import Theorems.hex_f0.hex_d4.Thm_GlobalTheory_AutFunCounterexample_gram_herm
import Theorems.hex_48.hex_21.Thm_GlobalTheory_TopExt_coefficient_mul_a_eq_one
import Theorems.hex_3c.hex_18.Thm_GlobalTheory_TopExt_exists_pt
import Theorems.hex_ca.hex_cc.Thm_GlobalTheory_TopExt_extM_map
import Theorems.hex_1a.hex_d1.Thm_GlobalTheory_TopExt_extM_mul
import Theorems.hex_5a.hex_65.Thm_GlobalTheory_TopExt_extM_mulVec
import Theorems.hex_a5.hex_47.Thm_GlobalTheory_TopExt_extM_one
import Theorems.hex_86.hex_fe.Thm_GlobalTheory_TopExt_extM_supp
import Theorems.hex_74.hex_e5.Thm_GlobalTheory_TopExt_finE_val
import Theorems.hex_fa.hex_86.Thm_GlobalTheory_TopExt_frM_iC
import Theorems.hex_f5.hex_42.Thm_GlobalTheory_TopExt_frM_iL
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_TopExt_hat_transport
import Theorems.hex_ab.hex_83.Thm_GlobalTheory_TopExt_infHom_val
import Theorems.hex_48.hex_ea.Thm_GlobalTheory_TopExt_ixE_inl
import Theorems.hex_4d.hex_c9.Thm_GlobalTheory_TopExt_ixE_inr
import Theorems.hex_6a.hex_2a.Thm_GlobalTheory_TopExt_map_incA_rhoF
import Theorems.hex_10.hex_a5.Thm_GlobalTheory_TopExt_mem_lat
import Theorems.hex_8c.hex_a7.Thm_GlobalTheory_TopExt_orthogonalSumProjection_mul_auxiliary
import Theorems.hex_21.hex_0b.Thm_GlobalTheory_TopExt_prj_emb
import Theorems.hex_8d.hex_66.Thm_GlobalTheory_TopExt_split_map
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
theorem colLat_frG (d : HermitianOrthogonalExtensionData A B 1 1) (f : GL (Fin A.rank) D.host.E) (hf : cT σ f.1 * A.gram * f.1 = 1) :
    colLat (frG d f.1 hf) = d.lat (colLat f) fun _ => 1 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    obtain ⟨x, rfl⟩ := (ixE d).surjective j
    rcases x with k | p
    · refine (mem_lat d _ _).2 ⟨fun a => f.1 a k, Submodule.subset_span ⟨k, rfl⟩, 0, zero_mem _, ?_⟩
      funext i
      show frM d f.1 i _ = _
      rw [ixE_inl, frM_iC, Matrix.mulVec_zero, add_zero]
      rfl
    · refine (mem_lat d _ _).2 ⟨0, zero_mem _, 1, fun _ => (FractionalIdeal.mem_one_iff _).2 ⟨1, map_one _⟩, ?_⟩
      funext i
      show frM d f.1 i _ = _
      rw [ixE_inr, frM_iL, Matrix.mulVec_zero, zero_add]
      simp [Matrix.mulVec, dotProduct]
  · rintro _ ⟨y, hy, u, hu, rfl⟩
    refine add_mem ?_ ?_
    · refine Submodule.span_induction (p := fun y _ => emb d *ᵥ y ∈ colLat (frG d f.1 hf)) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩
        refine Submodule.subset_span ⟨Formalism.L2.Col.Br.iC d.rank.symm k, ?_⟩
        funext i
        show frM d f.1 i _ = _
        rw [frM_iC]
        rfl
      · rw [Matrix.mulVec_zero]; exact zero_mem _
      · intro x y _ _ hx hy
        rw [Matrix.mulVec_add]; exact add_mem hx hy
      · intro s x _ hx
        rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ s hx
    · obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).1 (hu 0)
      have : d.a *ᵥ u = o • (fun i => (frG d f.1 hf).1 i (Formalism.L2.Col.Br.iL d.rank.symm)) := by
        funext i
        show _ = o • frM d f.1 i _
        rw [frM_iL, Algebra.smul_def, ho, mul_comm]
        simp [Matrix.mulVec, dotProduct]
      rw [this]
      exact Submodule.smul_mem _ o (Submodule.subset_span ⟨_, rfl⟩)
end GlobalTheory.TopExt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
end GlobalTheory.TopExt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutFunCounterexample
open Matrix Formalism.UG
variable {D : D7}
theorem hT_coord (V : HSp D) (x y : V.V) :
    V.hT x y = ∑ i, ∑ j, star (V.frame.repr x i) * V.gram i j * V.frame.repr y j := by
  conv_lhs => rw [← V.frame.sum_repr x, ← V.frame.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, HSpace.gram]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RingHom.id_apply, starRingEnd_apply, mul_comm]
end GlobalTheory.AutFunCounterexample
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AutFunCounterexample
open Matrix Formalism.UG
variable {D : D7}
end GlobalTheory.AutFunCounterexample
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
end GlobalTheory.TopExt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
end GlobalTheory.TopExt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
end GlobalTheory.TopExt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TopExt
open Formalism.UG GlobalTheory.AutFunCounterexample
variable {D : D7} {A B : HSp D}
local notation "σ" => (D.sp.cm.sig : D.host.E →+* D.host.E)
set_option maxHeartbeats 2000000
theorem top_abs (d : HermitianOrthogonalExtensionData A B 1 1) (S : Finset ℕ) (Λ : Submodule (𝓞 D.host.E) (Fin A.rank → D.host.E))
    (Λs : Submodule (𝓞 D.host.E) (Fin B.rank → D.host.E)) (hΛ : Λs = d.lat Λ fun _ => 1)
    (fr₀ : GL (Fin A.rank) D.host.E) (u₀ : GfC A) (hon : cT σ fr₀.1 * A.gram * fr₀.1 = 1)
    (hsu : ∃ (P : Finset (Pl D.host.E)) (e : AE D), IsIdemSum e P ∧ SuppAt e _ u₀.1 ∧ ∀ w ∈ P, Off S w)
    (hl : ∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat fr₀) ↔
      (Formalism.IndefR.Lev.finE A u₀.1).1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ) :
    ∃ (fr : GL (Fin B.rank) D.host.E) (u : GfC B),
      cT σ fr.1 * B.gram * fr.1 = 1 ∧
      (∃ (P : Finset (Pl D.host.E)) (e : AE D), IsIdemSum e P ∧ SuppAt e _ u.1 ∧ ∀ w ∈ P, Off S w) ∧
      (∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat fr) ↔
        (Formalism.IndefR.Lev.finE B u.1).1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λs) ∧
      (∀ i (k : Fin A.rank), fr.1 i (Formalism.L2.Col.Br.iC d.rank.symm k) = (emb d * fr₀.1) i k) ∧
      (∀ i, fr.1 i (Formalism.L2.Col.Br.iL d.rank.symm) = d.a i 0) ∧
      HMul.hMul (mt B u.1) ((emb d).map (incA D)) = HMul.hMul ((emb d).map (incA D)) (mt A u₀.1) ∧
      mt B u.1 *ᵥ (fun i => incA D (d.a i 0)) = fun i => incA D (d.a i 0) := by
  obtain ⟨g, hg⟩ := exists_pt d u₀.1
  have m3 : (prj d).map (incA D) * (emb d).map (incA D) = 1 := by
    rw [← Matrix.map_mul, prj_emb, Matrix.map_one _ (map_zero _) (map_one _)]
  have hgf : g ∈ GfC B := by
    have h0 : ((matHom A u₀.1).1).map (rhoI D) = 1 := congrArg Units.val (MonoidHom.mem_ker.1 u₀.2)
    refine MonoidHom.mem_ker.2 (Units.ext ?_)
    show (infHom B g).1 = 1
    rw [infHom_val, hg, extM_map, h0, extM_one]
  have hfin : (Formalism.IndefR.Lev.finE B g).1 = extM ((emb d).map (inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)))
      ((prj d).map (inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F))) (Formalism.IndefR.Lev.finE A u₀.1).1 := by
    rw [finE_val, finE_val, hg, extM_map, map_incA_rhoF, map_incA_rhoF]
  refine ⟨frG d fr₀.1 hon, ⟨g, hgf⟩, frM_on d _ hon, ?_, fun v => ?_, frM_iC d _, frM_iL d _, ?_, ?_⟩
  · obtain ⟨P, e, he, hs, ho⟩ := hsu
    refine ⟨P, e, he, fun i j => ?_, ho⟩
    exact (congrArg (fun X => (e + cA D e) * (X - 1) i j) hg).trans
      ((extM_supp _ _ _ _ hs i j).trans (congrArg (fun X => (X - 1) i j) hg.symm))
  · subst hΛ
    rw [colLat_frG d fr₀ hon]
    show _ ↔ (Formalism.IndefR.Lev.finE B g).1 *ᵥ v ∈ _
    rw [hfin]
    exact hat_transport (prj_emb d) (orthogonalSumProjection_mul_auxiliary d) (crd_emb d) (coefficient_mul_a_eq_one d) (split_map _ d) (mem_lat d _) (mem_lat d _) _ hl v
  · exact Eq.trans (congrArg (fun X : Matrix (Fin B.rank) (Fin B.rank) (AF D.host.F ⊗[D.host.F] D.host.E) =>
      HMul.hMul X ((emb d).map (incA D))) hg) (extM_mul _ _ _ m3)
  · have hq : (prj d).map (incA D) *ᵥ (fun i => incA D (d.a i 0)) = 0 := by
      funext l
      have := congrArg (incA D) (congrFun (congrFun (orthogonalSumProjection_mul_auxiliary d) l) 0)
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, map_sum] using this
    exact Eq.trans (congrArg (fun X : Matrix (Fin B.rank) (Fin B.rank) (AF D.host.F ⊗[D.host.F] D.host.E) =>
      X *ᵥ (fun i => incA D (d.a i 0))) hg) (extM_mulVec _ _ _ hq)
end GlobalTheory.TopExt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FunObj
theorem top_transport : ∀ (D : D7) (T : Type) (L : LevCh D T) (sc : Consts) (G : GridData L sc) (S : Finset ℕ)
    (fr₀ : GL (Fin (G.V (.grid D.R.m D.R.m)).rank) D.host.E) (u₀ : FinPt G (.grid D.R.m D.R.m)),
    Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) fr₀.1 * (G.V (.grid D.R.m D.R.m)).gram * fr₀.1 = 1 →
    (∃ (P : Finset (Pl D.host.E)) (e : AE D), IsIdemSum e P ∧ SuppAt e _ u₀.1 ∧ ∀ w ∈ P, Off S w) →
    (∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat fr₀) ↔
        (Formalism.IndefR.Lev.finE (G.V (.grid D.R.m D.R.m)) u₀.1).1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (G.Λ (.grid D.R.m D.R.m))) →
    ∃ (fr : GL (Fin (G.V (.top D.R.m)).rank) D.host.E) (u : FinPt G (.top D.R.m)),
      Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) fr.1 * (G.V (.top D.R.m)).gram * fr.1 = 1 ∧
      (∃ (P : Finset (Pl D.host.E)) (e : AE D), IsIdemSum e P ∧ SuppAt e _ u.1 ∧ ∀ w ∈ P, Off S w) ∧
      (∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat fr) ↔
        (Formalism.IndefR.Lev.finE (G.V (.top D.R.m)) u.1).1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (G.Λ (.top D.R.m))) ∧
      (∀ i (k : Fin (G.V (.grid D.R.m D.R.m)).rank), fr.1 i (Formalism.L2.Col.Br.iC G.sp.topDec.rank.symm k) =
        (frameMat _ _ G.sp.topDec.ι * fr₀.1) i k) ∧
      (∀ i, fr.1 i (Formalism.L2.Col.Br.iL G.sp.topDec.rank.symm) = G.sp.topDec.a i 0) ∧
      HMul.hMul (mt (G.V (.top D.R.m)) u.1) (topEmb G) = HMul.hMul (topEmb G) (mt (G.V (.grid D.R.m D.R.m)) u₀.1) ∧
      mt (G.V (.top D.R.m)) u.1 *ᵥ topVec G = topVec G := by
  intro D T L sc G S fr₀ u₀ hon hs hl
  exact GlobalTheory.TopExt.top_abs (A := G.V (.grid D.R.m D.R.m)) (B := G.V (.top D.R.m))
    G.sp.topDec S (G.Λ (.grid D.R.m D.R.m)) (G.Λ (.top D.R.m)) G.sp.topLat fr₀ u₀ hon hs hl
end GlobalTheory.FunObj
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T : Type) (L : LevCh D T) (sc : Consts) (G : GridData L sc) (S : Finset ℕ)
    (fr₀ : GL (Fin (G.V (.grid D.R.m D.R.m)).rank) D.host.E) (u₀ : FinPt G (.grid D.R.m D.R.m)),
    Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) fr₀.1 * (G.V (.grid D.R.m D.R.m)).gram * fr₀.1 = 1 →
    (∃ (P : Finset (Pl D.host.E)) (e : AE D), IsIdemSum e P ∧ SuppAt e _ u₀.1 ∧ ∀ w ∈ P, Off S w) →
    (∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat fr₀) ↔
        (Formalism.IndefR.Lev.finE (G.V (.grid D.R.m D.R.m)) u₀.1).1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (G.Λ (.grid D.R.m D.R.m))) →
    ∃ (fr : GL (Fin (G.V (.top D.R.m)).rank) D.host.E) (u : FinPt G (.top D.R.m)),
      Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) fr.1 * (G.V (.top D.R.m)).gram * fr.1 = 1 ∧
      (∃ (P : Finset (Pl D.host.E)) (e : AE D), IsIdemSum e P ∧ SuppAt e _ u.1 ∧ ∀ w ∈ P, Off S w) ∧
      (∀ v, v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (colLat fr) ↔
        (Formalism.IndefR.Lev.finE (G.V (.top D.R.m)) u.1).1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := D.host.F) (G.Λ (.top D.R.m))) ∧
      (∀ i (k : Fin (G.V (.grid D.R.m D.R.m)).rank), fr.1 i (Formalism.L2.Col.Br.iC G.sp.topDec.rank.symm k) =
        (frameMat _ _ G.sp.topDec.ι * fr₀.1) i k) ∧
      (∀ i, fr.1 i (Formalism.L2.Col.Br.iL G.sp.topDec.rank.symm) = G.sp.topDec.a i 0) ∧
      HMul.hMul (mt (G.V (.top D.R.m)) u.1) (topEmb G) = HMul.hMul (topEmb G) (mt (G.V (.grid D.R.m D.R.m)) u₀.1) ∧
      mt (G.V (.top D.R.m)) u.1 *ᵥ topVec G = topVec G := by
  first | exact @GlobalTheory.FunObj.top_transport | exact GlobalTheory.FunObj.top_transport | (intros; apply GlobalTheory.FunObj.top_transport <;> assumption)
