-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_regAt___valAt_15d6ddbb455a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:54:55.523362+00:00
-- url     : https://prove2.me/submissions/6f48f178-a32c-4d0c-a1ac-8059dcd86ca9

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_8f.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointRegular
import Theorems.hex_29.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_isMultiHomog_rename_block
import Theorems.hex_a3.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_aeval_comp_ringHom
import Theorems.hex_df.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_eval_rename_block
import Theorems.hex_65.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_rename_notMem
import Theorems.hex_ff.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_RegPhi_comp_mem_mcPts
import Theorems.hex_93.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_aeval_comp_ringHom
import Theorems.hex_4f.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_comp_mem_mcPts
import Theorems.hex_04.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_eval_rename_block
import Theorems.hex_f2.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_isMultiHomog_rename_block
import Theorems.hex_c2.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_rename_notMem
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.CovGraph.RegPhi
section Forms
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
end Forms
private theorem isHecke_div_and_resEtaPow_div {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    (y : (Σ k, ι k) → Ω) {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    mConeMap y g = C (aeval y g) * ∏ k, X k ^ d k := by
  have key : ∀ m ∈ g.support, (m.prod fun p e => (X p.1 : MvPolynomial K Ω) ^ e) = ∏ k, X k ^ d k := by
    intro m hm
    rw [Finsupp.prod_fintype _ _ (fun p => pow_zero _), Fintype.prod_sigma]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    dsimp only
    rw [Finset.prod_pow_eq_pow_sum, hg m hm k]
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [← key m hm]
  simp only [mConeMap, aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod,
    map_pow, algebraMap_int_eq, eq_intCast, map_intCast]
  ring
private theorem isPair_and_isPair_of_isTriple {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} {s : Ω} {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) {v1 v2 : ℂ}
    (H1 : IsValueAt y s z v1) (H2 : IsValueAt y s z v2) : v1 = v2 := by
  obtain ⟨d1, g1, h1, hg1, hh1, -, he1, hz1, rfl⟩ := H1
  obtain ⟨d2, g2, h2, hg2, hh2, -, he2, hz2, rfl⟩ := H2
  have hmem : g1 * h2 - g2 * h1 ∈ mCoordIdeal y := by
    rw [mCoordIdeal, RingHom.mem_ker, map_sub, map_mul, map_mul, isHecke_div_and_resEtaPow_div y hg1, isHecke_div_and_resEtaPow_div y hh2, isHecke_div_and_resEtaPow_div y hg2,
      isHecke_div_and_resEtaPow_div y hh1, he1, he2]
    simp only [map_mul]
    ring
  unfold mcPts at hz
  obtain ⟨-, hzP⟩ := hz
  have h0 := hzP _ hmem
  simp only [map_sub, map_mul] at h0
  rw [div_eq_div_iff hz1 hz2]
  linear_combination h0
end GlobalTheory.CompanionTheory.Ar.PB.CovGraph.RegPhi
end
end

set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovGraph.RegPhi
namespace GlobalTheory.CompanionTheory.Ar.PB.CovGraph.RegPhi
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M) (zb : (Σ k, baseIdx ι' M'.blk k) → ℂ) (s : M.Ω), zb ∈ mcPts (mCoordIdeal M'.x) → RegAt M.x (mCoordIdeal (zb ∘ Cv.v)) s → RegAt M'.x (mCoordIdeal zb) (Cv.φ s) ∧ valAt M'.x (Cv.φ s) zb = valAt M.x s (zb ∘ Cv.v) := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M K' _ ι' _ Φ' _ y' M' Cv zb s hzb hreg
  obtain ⟨d, g, h, hg, hh, hhn, he⟩ := hreg
  have hb := Cv.block
  have hxv : M'.x ∘ Cv.v = Cv.φ ∘ M.x := funext Cv.x_eq
  have hz' : zb ∘ Cv.v ∈ mcPts (mCoordIdeal M.x) := comp_mem_mcPts hb Cv.φ hxv hzb
  have hg' := isMultiHomog_rename_block hb hg
  have hh' := isMultiHomog_rename_block hb hh
  have hhn' := rename_notMem hb hhn
  have hae : ∀ f : MRing (baseIdx ι M.blk), aeval M'.x (rename Cv.v f) = Cv.φ (aeval M.x f) := by
    intro f
    rw [aeval_rename, hxv, aeval_comp_ringHom]
  have he' : aeval M'.x (rename Cv.v g) = Cv.φ s * aeval M'.x (rename Cv.v h) := by
    rw [hae, hae, he, map_mul]
  refine ⟨⟨_, _, _, hg', hh', hhn', he'⟩, ?_⟩
  have hcast : ∀ (w : (Σ k, baseIdx ι M.blk k) → ℂ) (f : MRing (baseIdx ι M.blk)),
      eval w (map (Int.castRingHom ℂ) f) = aeval w f := by
    intro w f
    rw [eval_map, aeval_def, algebraMap_int_eq]
  have hev : eval (zb ∘ Cv.v) (map (Int.castRingHom ℂ) h) ≠ 0 := by
    intro h0
    apply hhn
    rw [mCoordIdeal, RingHom.mem_ker, isHecke_div_and_resEtaPow_div _ hh, ← hcast, h0, map_zero, zero_mul]
  have hax : aeval M.x h ≠ 0 := by
    intro h0
    have hmem : h ∈ mCoordIdeal M.x := by
      rw [mCoordIdeal, RingHom.mem_ker, isHecke_div_and_resEtaPow_div _ hh, h0, map_zero, zero_mul]
    have hz2 := hz'
    unfold mcPts at hz2
    exact hev (hz2.2 _ hmem)
  have hv1 : IsValueAt M.x s (zb ∘ Cv.v)
      (eval (zb ∘ Cv.v) (map (Int.castRingHom ℂ) g) / eval (zb ∘ Cv.v) (map (Int.castRingHom ℂ) h)) :=
    ⟨d, g, h, hg, hh, hax, he, hev, rfl⟩
  have hv2 : IsValueAt M'.x (Cv.φ s) zb
      (eval (zb ∘ Cv.v) (map (Int.castRingHom ℂ) g) / eval (zb ∘ Cv.v) (map (Int.castRingHom ℂ) h)) := by
    refine ⟨_, _, _, hg', hh', ?_, he', ?_, ?_⟩
    · rw [hae]
      exact (map_ne_zero Cv.φ).2 hax
    · rw [eval_rename_block]
      exact hev
    · rw [eval_rename_block, eval_rename_block]
  have hex1 : ∃ v, IsValueAt M.x s (zb ∘ Cv.v) v := ⟨_, hv1⟩
  have hex2 : ∃ v, IsValueAt M'.x (Cv.φ s) zb v := ⟨_, hv2⟩
  unfold valAt
  rw [dif_pos hex1, dif_pos hex2, isPair_and_isPair_of_isTriple hzb hex2.choose_spec hv2, isPair_and_isPair_of_isTriple hz' hex1.choose_spec hv1]
end GlobalTheory.CompanionTheory.Ar.PB.CovGraph.RegPhi
