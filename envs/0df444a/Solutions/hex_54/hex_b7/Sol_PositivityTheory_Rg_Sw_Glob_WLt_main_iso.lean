-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.WLt.main_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:48:32.439137+00:00
-- url     : https://prove2.me/submissions/44ee3d38-a6f8-4a23-a9ff-53767c8e229f

import Definitions.hex_eb.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_WittLtC
import Definitions.hex_71.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_WittLtD
import Theorems.hex_1f.hex_d1.Thm_PositivityTheory_Rg_Sw_Glob_WLt_hyp_map
import Theorems.hex_68.hex_c6.Thm_PositivityTheory_Rg_Sw_Glob_WLt_index_hyp
import Theorems.hex_9e.hex_d3.Thm_PositivityTheory_Rg_Sw_Glob_WLt_hf_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_7c.hex_38.Thm_GlobalTheory_Inertia_negIndex_congr
import Theorems.hex_5e.hex_f3.Thm_GlobalTheory_Inertia_negIndex_fromBlocks
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_64.hex_85.Thm_GlobalTheory_Inertia_negIndex_submatrix_equiv
import Theorems.hex_cd.hex_5b.Thm_GlobalTheory_Inertia_posIndex_congr
import Theorems.hex_af.hex_06.Thm_GlobalTheory_Inertia_posIndex_fromBlocks
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_1a.hex_3c.Thm_GlobalTheory_Inertia_posIndex_submatrix_equiv
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_df.hex_6b.Thm_PositivityTheory_Rg_Sw_Glob_WLt_emb_cc
import Theorems.hex_ee.hex_b4.Thm_PositivityTheory_Rg_Sw_Glob_WLt_hf_congr
import Theorems.hex_3f.hex_13.Thm_PositivityTheory_Rg_Sw_Glob_WLt_hf_submatrix
import Theorems.hex_9b.hex_56.Thm_PositivityTheory_Rg_Sw_Glob_WLt_iso_gen
import Theorems.hex_4d.hex_0a.Thm_PositivityTheory_Rg_Sw_Glob_WLt_split
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


section
open Matrix NumberField GlobalTheory.Inertia
open scoped ComplexConjugate
noncomputable section
namespace PositivityTheory.Rg.Sw.Glob.WLt
open ReciprocityTheory.ChartRestriction.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
private theorem posIndex_negIndex_eq_one_add_of_hyperbolic_split {n : Type} [Fintype n] [DecidableEq n] {m : ℕ} {G : Matrix n n E}
    {G2 : Matrix (Fin m) (Fin m) E} {P : Matrix n n E} (e : Fin 2 ⊕ Fin m ≃ n) (hP : P.det ≠ 0)
    (hPG : Pᵀ * G * P.map FD.cc = (fromBlocks hyp 0 0 G2).submatrix e.symm e.symm)
    (hG2 : ∀ a b, FD.cc (G2 a b) = G2 b a) (τ : E →+* ℂ) :
    posIndex (G.map τ) = 1 + posIndex (G2.map τ) ∧ negIndex (G.map τ) = 1 + negIndex (G2.map τ) := by
  have hQ : (P.map τ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero τ).2 hP
  have hmap : (P.map τ)ᵀ * G.map τ * (P.map τ).map (starRingEnd ℂ) =
      ((fromBlocks hyp 0 0 G2).submatrix e.symm e.symm).map τ := by
    rw [← hPG, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    congr 1
    ext i j
    simp [emb_cc]
  have hH1 : ((hyp : Matrix (Fin 2) (Fin 2) E).map τ).IsHermitian := by
    rw [hyp_map]
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hH2 : (G2.map τ).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [Matrix.map_apply]
    rw [← starRingEnd_apply, ← emb_cc, hG2]
  have hblk : ((fromBlocks hyp 0 0 G2).submatrix e.symm e.symm).map τ =
      (fromBlocks ((hyp : Matrix (Fin 2) (Fin 2) E).map τ) 0 0 (G2.map τ)).submatrix e.symm e.symm := by
    rw [← Matrix.submatrix_map, Matrix.fromBlocks_map]
    simp
  obtain ⟨h1, h2⟩ := index_hyp (E := E) τ
  constructor
  · rw [← posIndex_congr (G.map τ) hQ, hmap, hblk, posIndex_submatrix_equiv,
      posIndex_fromBlocks hH1 hH2, h1]
  · rw [← negIndex_congr (G.map τ) hQ, hmap, hblk, negIndex_submatrix_equiv,
      negIndex_fromBlocks hH1 hH2, h2]
end PositivityTheory.Rg.Sw.Glob.WLt
end
end

set_option autoImplicit false
open Matrix NumberField GlobalTheory.Inertia
open scoped ComplexConjugate
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.WLt
open ReciprocityTheory.ChartRestriction.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
set_option maxHeartbeats 1600000
namespace PositivityTheory.Rg.Sw.Glob.WLt
theorem _root_.solution : ∀ (k : ℕ) {n : Type} [Fintype n] [DecidableEq n] (G : Matrix n n E),
    (∀ a b, FD.cc (G a b) = G b a) → G.det ≠ 0 → 2 * k < Fintype.card n →
    (∀ τ : E →+* ℂ, k ≤ posIndex (G.map τ) ∧ k ≤ negIndex (G.map τ)) →
    ∃ W : Submodule E (n → E), Module.finrank E W = k ∧ ∀ x ∈ W, ∀ y ∈ W, hf G x y = 0 := fun
  | 0 => by
    intro G _ _ _ _
    refine ⟨⊥, by simp, ?_⟩
    intro x hx y hy
    rw [Submodule.mem_bot] at hx
    subst hx
    simp [hf]
  | k + 1 => by
    rename_i n _ _
    intro G hG hdet hcard hidx
    have h3 : 3 ≤ Fintype.card n := by omega
    obtain ⟨z, hz, hzz⟩ := iso_gen G hG hdet h3 (fun τ =>
      ⟨le_trans (Nat.le_add_left 1 k) (hidx τ).1, le_trans (Nat.le_add_left 1 k) (hidx τ).2⟩)
    obtain ⟨m, e, G2, P, hP, hPG, hG2, hdet2⟩ := split hG hdet hz hzz
    have hm := Fintype.card_congr e
    simp at hm
    obtain ⟨W2, hW2r, hW2⟩ := solution k G2 hG2 hdet2 (by simp; omega) (fun τ => by
      obtain ⟨h1, h2⟩ := posIndex_negIndex_eq_one_add_of_hyperbolic_split e hP hPG hG2 τ
      obtain ⟨h4, h5⟩ := hidx τ
      exact ⟨by omega, by omega⟩)
    let ψ : E × W2 →ₗ[E] (Fin 2 ⊕ Fin m → E) :=
      { toFun := fun p => Sum.elim ![p.1, 0] (p.2 : Fin m → E)
        map_add' := by
          intro p q
          ext (i | i)
          · fin_cases i <;> simp
          · simp
        map_smul' := by
          intro c p
          ext (i | i)
          · fin_cases i <;> simp
          · simp }
    let L : (Fin 2 ⊕ Fin m → E) →ₗ[E] (n → E) := P.mulVecLin ∘ₗ LinearMap.funLeft E E e.symm
    have hLapp : ∀ u, L u = P *ᵥ (u ∘ e.symm) := fun u => rfl
    have hψ : Function.Injective ψ := by
      intro p q hpq
      have h1 := congrFun hpq (Sum.inl 0)
      have h2 : ∀ i, (p.2 : Fin m → E) i = (q.2 : Fin m → E) i := fun i => congrFun hpq (Sum.inr i)
      simp [ψ] at h1
      exact Prod.ext h1 (Subtype.ext (funext h2))
    have hL : Function.Injective L := by
      have hu : Function.Injective P.mulVec :=
        Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.2 hP))
      exact hu.comp (LinearMap.funLeft_injective_of_surjective E E _ e.symm.surjective)
    have hinj : Function.Injective (L ∘ₗ ψ) := by
      rw [LinearMap.coe_comp]
      exact hL.comp hψ
    have key : ∀ u u' : Fin 2 ⊕ Fin m → E, hf G (L u) (L u') = hf (fromBlocks hyp 0 0 G2) u u' := by
      intro u u'
      have := hf_congr G P (u ∘ e.symm) (u' ∘ e.symm)
      rw [hPG, hf_submatrix] at this
      rw [hLapp, hLapp]
      simpa [Function.comp_def] using this.symm
    refine ⟨LinearMap.range (L ∘ₗ ψ), ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_self, hW2r]
      ring
    · intro x hx y hy
      obtain ⟨p, rfl⟩ := LinearMap.mem_range.1 hx
      obtain ⟨q, rfl⟩ := LinearMap.mem_range.1 hy
      show hf G (L (ψ p)) (L (ψ q)) = 0
      rw [key, hf_blocks]
      have e1 : ∀ r : E × W2, (ψ r ∘ Sum.inl) = ![r.1, 0] := by
        intro r
        funext i
        simp [ψ]
      have e2 : ∀ r : E × W2, (ψ r ∘ Sum.inr) = (r.2 : Fin m → E) := by
        intro r
        funext i
        simp [ψ]
      rw [e1, e2, e1, e2, hW2 _ p.2.2 _ q.2.2]
      simp [hf, hyp, dotProduct, mulVec, Fin.sum_univ_two]
end PositivityTheory.Rg.Sw.Glob.WLt
