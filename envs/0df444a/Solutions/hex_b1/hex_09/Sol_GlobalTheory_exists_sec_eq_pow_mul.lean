-- Prove2me | solution 1 for GlobalTheory.exists_sec_eq_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:11:15.503094+00:00
-- url     : https://prove2.me/submissions/42f235b6-f63b-43d7-bf1f-37d270198843

import Mathlib
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Theorems.hex_d1.hex_df.Thm_GlobalTheory_exists_sec_of_refinement
import Theorems.hex_17.hex_f8.Thm_GlobalTheory_exists_finite_affine_refinement
import Theorems.hex_b8.hex_08.Thm_GlobalTheory_exists_pow_mul_gs_eq_zero
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_ac.hex_ec.Thm_GlobalTheory_LBGerm_gs_secOn
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_LBGerm_gs_sub
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_7f.hex_76.Thm_GlobalTheory_mem_nonzeroLocus_iff_powFn
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X : Scheme.{0}}
variable {L : LB X} {m n : ℕ}
namespace GlobalTheory
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (s : (lbPow L n).Sec)
    (t : ∀ J : PUnit → L.ι, Γ(X, nonzeroLocus s ⊓ powChart L J)) (ht : t ∈ secOn (lbPow L m) (nonzeroLocus s)) :
    ∃ N : ℕ, ∀ k, N ≤ k → ∃ u : (lbPow L (m + n * k)).Sec, ∀ J,
      resG X (inf_le_right : nonzeroLocus s ⊓ powChart L J ≤ powChart L J) (powFn u J) =
        resG X (inf_le_right : nonzeroLocus s ⊓ powChart L J ≤ powChart L J) (powFn s J) ^ k * t J := by
  obtain ⟨α, _, W, J, hWa, hW, hc⟩ : ∃ (α : Type) (_ : Fintype α) (W : α → X.Opens) (J : α → PUnit → L.ι),
      (∀ a, IsAffineOpen (W a)) ∧ (∀ a, W a ≤ powChart L (J a)) ∧ ∀ y : X, ∃ a, y ∈ W a :=
    exists_finite_affine_refinement (isLB_lbPow hL 0)
  have htc : ∀ (y : X) (I I' : PUnit → L.ι), y ∈ nonzeroLocus s → y ∈ powChart L I → y ∈ powChart L I' →
      gs (𝟙 X) y _ (t I) = (gm (𝟙 X) y (L.U (I PUnit.unit) ⊓ L.U (I' PUnit.unit))
        (L.g (I PUnit.unit) (I' PUnit.unit))).val ^ m * gs (𝟙 X) y _ (t I') := fun y I I' hs hI hI' => by
    have e := gs_secOn ht y I I' hs hI hI'
    rw [gm_lbPow_g m (𝟙 X) y I I' hI hI', Units.val_pow_eq_pow_val] at e
    exact e
  have hb : ∀ (V : X.Opens) (I : PUnit → L.ι) (hV : V ≤ powChart L I) (y : X),
      y ∈ X.basicOpen (resG X hV (powFn s I)) → y ∈ nonzeroLocus s := fun V I hV y hy => by
    have hy₁ : y ∈ V := X.basicOpen_le _ hy
    have hs := (isUnit_gs_iff (𝟙 X) y _ hy₁ _).2 hy
    rwa [gs_res _ y _ hy₁, ← mem_nonzeroLocus_iff_powFn s (hV hy₁)] at hs
  have step₁ : ∀ a, ∃ (e : ℕ) (v : Γ(X, W a)), ∀ y ∈ W a, y ∈ nonzeroLocus s →
      gs (𝟙 X) y _ v = gs (𝟙 X) y _ (powFn s (J a)) ^ e * gs (𝟙 X) y _ (t (J a)) := fun a => by
    have le : X.basicOpen (resG X (hW a) (powFn s (J a))) ≤ nonzeroLocus s ⊓ powChart L (J a) :=
      fun y hy => ⟨hb _ _ _ y hy, hW a (X.basicOpen_le _ hy)⟩
    obtain ⟨e, v, hv⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated X (W a) (hWa a).isCompact
      (hWa a).isQuasiSeparated (resG X (hW a) (powFn s (J a))) (resG X le (t (J a)))
    have hv' : resG X (X.basicOpen_le _) v =
        resG X (X.basicOpen_le _) (resG X (hW a) (powFn s (J a))) ^ e * resG X le (t (J a)) := hv
    refine ⟨e, v, fun y hy hs => ?_⟩
    have hy' : y ∈ X.basicOpen (resG X (hW a) (powFn s (J a))) := (isUnit_gs_iff (𝟙 X) y _ hy _).1 (by
      rw [gs_res _ y _ hy]; exact (mem_nonzeroLocus_iff_powFn s (hW a hy)).1 hs)
    have e₁ := congrArg (gs (𝟙 X) y _) hv'
    rwa [gs_res _ y _ hy', gs_mul _ y _ hy', gs_pow _ y _ hy', gs_res _ y _ hy', gs_res _ y _ hy,
      gs_res _ y _ hy'] at e₁
  choose e v hv using step₁
  obtain ⟨N₁, v', hv'⟩ : ∃ (N₁ : ℕ) (v' : ∀ a, Γ(X, W a)), ∀ a, ∀ y ∈ W a, y ∈ nonzeroLocus s →
      gs (𝟙 X) y _ (v' a) = gs (𝟙 X) y _ (powFn s (J a)) ^ N₁ * gs (𝟙 X) y _ (t (J a)) :=
    ⟨Finset.univ.sup e, fun a => resG X (hW a) (powFn s (J a)) ^ (Finset.univ.sup e - e a) * v a, fun a y hy hs => by
      rw [gs_mul _ y _ hy, gs_pow _ y _ hy, gs_res _ y _ hy, hv a y hy hs, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Finset.le_sup (f := e) (Finset.mem_univ a))]⟩
  have step₂ : ∀ p : α × α, ∃ d : ℕ, ∀ y ∈ W p.1 ⊓ W p.2, gs (𝟙 X) y _ (powFn s (J p.1)) ^ d *
      (gs (𝟙 X) y _ (v' p.1) - (gm (𝟙 X) y (L.U (J p.1 PUnit.unit) ⊓ L.U (J p.2 PUnit.unit))
        (L.g (J p.1 PUnit.unit) (J p.2 PUnit.unit))).val ^ (m + n * N₁) * gs (𝟙 X) y _ (v' p.2)) = 0 := by
    rintro ⟨a, b⟩
    have hcpt : IsCompact ((W a ⊓ W b : X.Opens) : Set X) :=
      QuasiSeparatedSpace.inter_isCompact _ _ (W a).isOpen (hWa a).isCompact (W b).isOpen (hWa b).isCompact
    have le : W a ⊓ W b ≤ L.U (J a PUnit.unit) ⊓ L.U (J b PUnit.unit) :=
      fun y hy => ⟨mem_powChart.1 (hW a hy.1), mem_powChart.1 (hW b hy.2)⟩
    have hx : ∀ y ∈ W a ⊓ W b, gs (𝟙 X) y (W a ⊓ W b) (resG X inf_le_left (v' a) -
        resG X le (L.g (J a PUnit.unit) (J b PUnit.unit)).val ^ (m + n * N₁) * resG X inf_le_right (v' b)) =
        gs (𝟙 X) y _ (v' a) - (gm (𝟙 X) y (L.U (J a PUnit.unit) ⊓ L.U (J b PUnit.unit))
          (L.g (J a PUnit.unit) (J b PUnit.unit))).val ^ (m + n * N₁) * gs (𝟙 X) y _ (v' b) := fun y hy => by
      rw [gs_sub _ y _ hy, gs_mul _ y _ hy, gs_pow _ y _ hy, gs_res _ y _ hy, gs_res _ y _ hy, gs_res _ y _ hy,
        gs_unit (𝟙 X) y _ (le hy)]
    obtain ⟨d, hd⟩ := exists_pow_mul_gs_eq_zero hcpt (resG X (inf_le_left.trans (hW a)) (powFn s (J a))) _
      fun y hy => by
        have hy₁ : y ∈ W a ⊓ W b := X.basicOpen_le _ hy
        have hs := hb _ _ _ y hy
        refine (hx y hy₁).trans ?_
        rw [hv' a y hy₁.1 hs, hv' b y hy₁.2 hs, htc y (J a) (J b) hs (hW a hy₁.1) (hW b hy₁.2),
          gs_powFn_compat s (𝟙 X) y (J a) (J b) (hW a hy₁.1) (hW b hy₁.2)]
        ring
    refine ⟨d, fun y hy => ?_⟩
    have := hd y hy
    rwa [hx y hy, gs_res _ y _ hy] at this
  choose d hd using step₂
  refine ⟨N₁ + Finset.univ.sup d, fun k hk => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, k = N₁ + c := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) hk)
  have hc' : Finset.univ.sup d ≤ c := Nat.le_of_add_le_add_left hk
  have hz : ∀ a, ∀ y ∈ W a, gs (𝟙 X) y _ (resG X (hW a) (powFn s (J a)) ^ c * v' a) =
      gs (𝟙 X) y _ (powFn s (J a)) ^ c * gs (𝟙 X) y _ (v' a) := fun a y hy => by
    rw [gs_mul _ y _ hy, gs_pow _ y _ hy, gs_res _ y _ hy]
  obtain ⟨u, hu⟩ := exists_sec_of_refinement (isLB_lbPow hL (m + n * (N₁ + c))) W J hW hc
    (fun a => resG X (hW a) (powFn s (J a)) ^ c * v' a) fun y a b ha hb => by
      obtain ⟨c', hc''⟩ := Nat.exists_eq_add_of_le ((Finset.le_sup (f := d) (Finset.mem_univ (a, b))).trans hc')
      have e₁ := hd (a, b) y ⟨ha, hb⟩
      have e₂ := gs_powFn_compat s (𝟙 X) y (J a) (J b) (hW a ha) (hW b hb)
      rw [hz a y ha, hz b y hb, gm_lbPow_g _ (𝟙 X) y (J a) (J b) (hW a ha) (hW b hb), Units.val_pow_eq_pow_val]
      dsimp only at e₁
      rw [e₂] at e₁ ⊢
      rw [hc'']
      generalize gs (𝟙 X) y _ (powFn s (J b)) = σ at e₁ ⊢
      generalize Units.val (gm (𝟙 X) y _ (L.g (J a PUnit.unit) (J b PUnit.unit))) = γ at e₁ ⊢
      linear_combination (γ ^ n * σ) ^ c' * e₁
  refine ⟨u, fun I => fn_ext fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := hc y
  have e₁ := hu y I a hy.2 ha
  rw [hz a y ha, gm_lbPow_g _ (𝟙 X) y I (J a) hy.2 (hW a ha), Units.val_pow_eq_pow_val, hv' a y ha hy.1] at e₁
  rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_pow _ y _ hy, gs_res _ y _ hy, htc y I (J a) hy.1 hy.2 (hW a ha),
    gs_powFn_compat s (𝟙 X) y I (J a) hy.2 (hW a ha)]
  refine Eq.trans e₁ ?_
  ring
end GlobalTheory
