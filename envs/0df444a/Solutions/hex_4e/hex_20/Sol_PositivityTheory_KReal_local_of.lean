-- Prove2me | solution 1 for PositivityTheory.KReal.local_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:40.346959+00:00
-- url     : https://prove2.me/submissions/1dfc66f4-8953-4a2e-9780-be118d6cebc2

import Definitions.hex_4b.hex_23.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasGl
import Definitions.hex_19.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreMain
import Theorems.hex_bf.hex_cd.Thm_P2M_PositivityTheory_KReal_le_genG__33d9f57319d5
import Theorems.hex_2b.hex_77.Thm_P2M_PositivityTheory_KReal_genG_le__7406e1e366d6
import Theorems.hex_f2.hex_6a.Thm_P2M_PositivityTheory_KReal_genG_stable__4f7854dba109
import Theorems.hex_98.hex_44.Thm_P2M_PositivityTheory_KReal_sameBlock_symm__985863349e6d
import Theorems.hex_ba.hex_3b.Thm_PositivityTheory_KReal_casK_mem
import Theorems.hex_85.hex_1c.Thm_PositivityTheory_KReal_casK_intertw
import Theorems.hex_41.hex_6b.Thm_PI_FJMF_inner_zero_right
import Theorems.hex_ab.hex_15.Thm_PositivityTheory_KReal_CasGl_sb_iff
import Theorems.hex_06.hex_06.Thm_PositivityTheory_KReal_cas_bound_gl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
namespace PositivityTheory.KReal
section Gen
variable {r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
private theorem sameBlock_trans_real_seminorm_filtration {r s : ℕ} {a b c : Ix r s} (h1 : sameBlock a b) (h2 : sameBlock b c) :
    sameBlock a c :=
  (CasGl.sb_iff _ _).2 (((CasGl.sb_iff _ _).1 h1).trans ((CasGl.sb_iff _ _).1 h2))
private theorem sameBlock_refl_real_seminorm_filtration {r s : ℕ} (a : Ix r s) : sameBlock a a :=
  (CasGl.sb_iff _ _).2 rfl
private theorem posC_props_and_sameBlock_trichotomy {r s : ℕ} (a b : Ix r s) :
    (posC a b → sameBlock a b) ∧ (posC a b → a ≠ b) ∧ (posC a b → ¬ posC b a) ∧
      (sameBlock a b → a = b ∨ posC a b ∨ posC b a) := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [posC, sameBlock, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      not_false_eq_true, true_implies, false_implies, implies_true, and_true, true_and,
      false_or, or_false, not_lt] <;> omega
end Gen
end PositivityTheory.KReal
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
namespace PositivityTheory.KReal
theorem _root_.solution (act : Mat r s →ₗ[ℂ] Module.End ℂ M) (hL : IsLie act) (La : Ix r s → ℚ)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    (ρ : Ix r s → Ix r s → Module.End ℂ A) (ι : A →ₗ[ℂ] M) (f : A)
    (hadj : AdjK ρ) (hgl : GlK ρ) (hw : HwK ρ La f)
    (hι : ∀ a b, sameBlock a b → ∀ u, ι (ρ a b u) = act (Eab a b) (ι u))
    (hs : StarK act (LinearMap.range ι) ((casW La : ℚ) : ℝ)) (h0 : ι f ≠ 0) :
    ∃ R : Submodule ℂ M, ι f ∉ R ∧ ∀ N : Submodule ℂ M, N ≤ genG act (Submodule.span ℂ {ι f}) →
      (∀ W, ∀ x ∈ N, act W x ∈ N) → N ≠ genG act (Submodule.span ℂ {ι f}) → N ≤ R := by
  classical
  have hsym : ∀ {a b : Ix r s}, sameBlock a b → sameBlock b a := fun h => sameBlock_symm' h
  set B : Submodule ℂ A := sInf {W | f ∈ W ∧ ∀ a b, posC b a → ∀ x ∈ W, ρ a b x ∈ W} with hB
  have hfB : f ∈ B := by
    simp only [hB, Submodule.mem_sInf, Set.mem_setOf_eq]
    exact fun W hW => hW.1
  have hBlow : ∀ a b, posC b a → ∀ x ∈ B, ρ a b x ∈ B := by
    intro a b hab x hx
    simp only [hB, Submodule.mem_sInf, Set.mem_setOf_eq] at hx ⊢
    exact fun W hW => hW.2 a b hab x (hx W hW)
  have hBmin : ∀ W : Submodule ℂ A, f ∈ W → (∀ a b, posC b a → ∀ x ∈ W, ρ a b x ∈ W) → B ≤ W :=
    fun W h1 h2 => sInf_le ⟨h1, h2⟩
  have hBK : KSt ρ B := by
    set B' : Submodule ℂ A := B ⊓ ⨅ c, ⨅ d, ⨅ (_ : sameBlock c d), B.comap (ρ c d) with hB'
    have mem' : ∀ u, u ∈ B' ↔ u ∈ B ∧ ∀ c d, sameBlock c d → ρ c d u ∈ B := by
      intro u
      simp [hB', Submodule.mem_iInf]
    have hle : B ≤ B' := by
      refine hBmin _ ?_ ?_
      · rw [mem']
        refine ⟨hfB, fun c d hcd => ?_⟩
        rcases (posC_props_and_sameBlock_trichotomy c d).2.2.2 hcd with rfl | h | h
        · rw [hw.1 c]
          exact B.smul_mem _ hfB
        · rw [hw.2 c d h]
          exact B.zero_mem
        · exact hBlow c d h f hfB
      · intro a b hab x hx
        rw [mem'] at hx ⊢
        refine ⟨hBlow a b hab x hx.1, fun c d hcd => ?_⟩
        have hab' : sameBlock a b := hsym ((posC_props_and_sameBlock_trichotomy b a).1 hab)
        have hc := LinearMap.congr_fun (hgl c d a b hcd hab') x
        have e : ρ c d (ρ a b x) = ρ a b (ρ c d x) +
            ((if d = a then ρ c b else 0) - (if b = c then ρ a d else 0)) x := by
          rw [← hc, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
          abel
        rw [e]
        refine B.add_mem (hBlow a b hab _ (hx.2 c d hcd)) ?_
        rw [LinearMap.sub_apply]
        refine B.sub_mem ?_ ?_
        · split_ifs with h1
          · subst h1
            exact hx.2 c b (sameBlock_trans_real_seminorm_filtration hcd hab')
          · simp
        · split_ifs with h1
          · subst h1
            exact hx.2 a d (sameBlock_trans_real_seminorm_filtration hab' hcd)
          · simp
    intro a b hab x hx
    exact ((mem' x).1 (hle hx)).2 a b hab
  have hkill : ∀ g ∈ B, (∀ a b, posC a b → ρ a b g = 0) → ⟪g, f⟫_ℂ = 0 → g = 0 := by
    intro g hg hgk hgf
    have hZ : B ≤ (ℂ ∙ g)ᗮ := by
      refine hBmin _ ?_ ?_
      · rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact hgf
      · intro a b hab x _
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        have hsb : sameBlock b a := (posC_props_and_sameBlock_trichotomy b a).1 hab
        rw [← hadj b a hsb g x, hgk b a hab, inner_zero_left]
    have := hZ hg
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact inner_self_eq_zero.mp this
  have hirr : ∀ W : Submodule ℂ A, W ≤ B → KSt ρ W → f ∉ W → W = ⊥ := by
    intro W hWB hWK hfW
    have hWpK : KSt ρ Wᗮ := by
      intro a b hab x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro u hu
      rw [← hadj b a (hsym hab) u x]
      exact hx _ (hWK b a (hsym hab) u hu)
    have hfs : f ∈ W ⊔ Wᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
      exact Submodule.mem_top
    obtain ⟨w0, hw0, v0, hv0, hfwv⟩ := Submodule.mem_sup.mp hfs
    have hort : ⟪w0, v0⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hw0 hv0
    have hort' : ⟪v0, w0⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal hw0 hv0
    have hkw : ∀ a b, posC a b → ρ a b w0 = 0 ∧ ρ a b v0 = 0 := by
      intro a b hab
      have hsb := (posC_props_and_sameBlock_trichotomy a b).1 hab
      have h1 : ρ a b w0 ∈ W := hWK a b hsb w0 hw0
      have h2 : ρ a b v0 ∈ Wᗮ := hWpK a b hsb v0 hv0
      have h3 : ρ a b w0 = - ρ a b v0 := by
        rw [eq_neg_iff_add_eq_zero, ← map_add, hfwv, hw.2 a b hab]
      have h4 : ρ a b w0 = 0 := by
        have : ρ a b w0 ∈ W ⊓ Wᗮ := ⟨h1, by rw [h3]; exact Wᗮ.neg_mem h2⟩
        rw [Submodule.inf_orthogonal_eq_bot] at this
        exact this
      refine ⟨h4, ?_⟩
      rw [h4] at h3
      exact neg_eq_zero.mp h3.symm
    have hv0B : v0 ∈ B := by
      have : v0 = f - w0 := by rw [← hfwv]; abel
      rw [this]
      exact B.sub_mem hfB (hWB hw0)
    set α := ⟪w0, w0⟫_ℂ with hα
    set β := ⟪v0, v0⟫_ℂ with hβ
    have hg : β • w0 - α • v0 = 0 := by
      refine hkill _ (B.sub_mem (B.smul_mem _ (hWB hw0)) (B.smul_mem _ hv0B)) ?_ ?_
      · intro x y hxy
        rw [map_sub, map_smul, map_smul, (hkw x y hxy).1, (hkw x y hxy).2]
        simp
      · rw [← hfwv, inner_sub_left, inner_smul_left, inner_smul_left, inner_add_right,
          inner_add_right, hort, hort']
        have ca : (starRingEnd ℂ) α = α := inner_self_conj w0
        have cb : (starRingEnd ℂ) β = β := inner_self_conj v0
        rw [ca, cb]
        ring
    have hab0 : β * α = 0 := by
      have := congrArg (fun z => ⟪w0, z⟫_ℂ) hg
      simp only [inner_sub_right, inner_smul_right, hort, inner_zero_right, mul_zero,
        sub_zero] at this
      exact this
    rcases mul_eq_zero.mp hab0 with hb | ha
    · exfalso
      have : v0 = 0 := inner_self_eq_zero.mp hb
      rw [this, add_zero] at hfwv
      exact hfW (hfwv ▸ hw0)
    · have : w0 = 0 := inner_self_eq_zero.mp ha
      rw [this, zero_add] at hfwv
      have hBW : B ≤ Wᗮ := hBmin _ (hfwv ▸ hv0) (fun a b hab x hx =>
        hWpK a b (hsym ((posC_props_and_sameBlock_trichotomy b a).1 hab)) x hx)
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hx (hBW (hWB hx)))
  set c0 : ℝ := ((casW La : ℚ) : ℝ) with hc0
  have hcomm : ∀ c d, sameBlock c d → casK ρ * ρ c d = ρ c d * casK ρ := by
    intro c d hcd
    rw [← sub_eq_zero]
    set X : Ix r s → Module.End ℂ A := fun b => if sameBlock c b then ρ c b * ρ b d else 0 with hX
    set Y : Ix r s → Module.End ℂ A := fun a => if sameBlock a d then ρ a d * ρ c a else 0 with hY
    have t1 : ∀ a b, sameBlock a b → ρ a b * (if a = c then ρ b d else 0) = if a = c then X b else 0 := by
      intro a b hab
      by_cases h : a = c
      · subst h
        rw [if_pos rfl, if_pos rfl, hX]
        dsimp only
        rw [if_pos hab]
      · rw [if_neg h, if_neg h, mul_zero]
    have t2 : ∀ a b, sameBlock a b → ρ a b * (if d = b then ρ c a else 0) = if b = d then Y a else 0 := by
      intro a b hab
      by_cases h : b = d
      · subst h
        rw [if_pos rfl, if_pos rfl, hY]
        dsimp only
        rw [if_pos hab]
      · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
    have t3 : ∀ a b, sameBlock a b → (if b = c then ρ a d else 0) * ρ b a = if b = c then Y a else 0 := by
      intro a b hab
      by_cases h : b = c
      · subst h
        rw [if_pos rfl, if_pos rfl, hY]
        dsimp only
        rw [if_pos (sameBlock_trans_real_seminorm_filtration hab hcd)]
      · rw [if_neg h, if_neg h, zero_mul]
    have t4 : ∀ a b, sameBlock a b → (if d = a then ρ c b else 0) * ρ b a = if a = d then X b else 0 := by
      intro a b hab
      by_cases h : a = d
      · subst h
        rw [if_pos rfl, if_pos rfl, hX]
        dsimp only
        rw [if_pos (sameBlock_trans_real_seminorm_filtration hcd hab)]
      · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
    have n1 : ∀ a b, ¬ sameBlock a b → (if a = c then X b else 0) = 0 := by
      intro a b hab
      by_cases h : a = c
      · subst h
        rw [if_pos rfl, hX]
        dsimp only
        rw [if_neg hab]
      · rw [if_neg h]
    have n2 : ∀ a b, ¬ sameBlock a b → (if a = d then X b else 0) = 0 := by
      intro a b hab
      by_cases h : a = d
      · subst h
        rw [if_pos rfl, hX]
        dsimp only
        rw [if_neg (fun h' => hab (sameBlock_trans_real_seminorm_filtration (hsym hcd) h'))]
      · rw [if_neg h]
    have n3 : ∀ a b, ¬ sameBlock a b → (if b = c then Y a else 0) = 0 := by
      intro a b hab
      by_cases h : b = c
      · subst h
        rw [if_pos rfl, hY]
        dsimp only
        rw [if_neg (fun h' => hab (sameBlock_trans_real_seminorm_filtration h' (hsym hcd)))]
      · rw [if_neg h]
    have n4 : ∀ a b, ¬ sameBlock a b → (if b = d then Y a else 0) = 0 := by
      intro a b hab
      by_cases h : b = d
      · subst h
        rw [if_pos rfl, hY]
        dsimp only
        rw [if_neg hab]
      · rw [if_neg h]
    have hterm : ∀ a b, (if sameBlock a b then ρ a b * ρ b a else 0) * ρ c d -
        ρ c d * (if sameBlock a b then ρ a b * ρ b a else 0) =
        (if a = c then X b else 0) - (if a = d then X b else 0) +
          ((if b = c then Y a else 0) - (if b = d then Y a else 0)) := by
      intro a b
      by_cases hab : sameBlock a b
      · rw [if_pos hab]
        have e : ρ a b * ρ b a * ρ c d - ρ c d * (ρ a b * ρ b a) =
            ρ a b * (ρ b a * ρ c d - ρ c d * ρ b a) + (ρ a b * ρ c d - ρ c d * ρ a b) * ρ b a := by
          noncomm_ring
        rw [e, hgl b a c d (hsym hab) hcd, hgl a b c d hab hcd, mul_sub, sub_mul,
          t1 a b hab, t2 a b hab, t3 a b hab, t4 a b hab]
        abel
      · rw [if_neg hab, n1 a b hab, n2 a b hab, n3 a b hab, n4 a b hab]
        simp
    calc casK ρ * ρ c d - ρ c d * casK ρ = ∑ a, ∑ b, ((if a = c then X b else 0) -
          (if a = d then X b else 0) + ((if b = c then Y a else 0) - (if b = d then Y a else 0))) := by
          simp only [casK, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, hterm]
      _ = 0 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [Finset.sum_comm (f := fun a b => if a = c then X b else 0),
            Finset.sum_comm (f := fun a b => if a = d then X b else 0)]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self, add_zero]
  have hfe : casK ρ f = ((c0 : ℝ) : ℂ) • f := by
    have hterm : ∀ a b, (if sameBlock a b then ρ a b * ρ b a else 0) f =
        (((if a = b then La a ^ 2 else 0) + (if posC a b then La a - La b else 0) : ℚ) : ℂ) • f := by
      intro a b
      by_cases hsb : sameBlock a b
      · rw [if_pos hsb, Module.End.mul_apply]
        rcases (posC_props_and_sameBlock_trichotomy a b).2.2.2 hsb with rfl | h | h
        · rw [hw.1 a, map_smul, hw.1 a, smul_smul, if_pos rfl, if_neg (fun h' => (posC_props_and_sameBlock_trichotomy a a).2.1 h' rfl)]
          push_cast
          ring_nf
        · have hc := LinearMap.congr_fun (hgl a b b a hsb (hsym hsb)) f
          simp only [LinearMap.sub_apply, Module.End.mul_apply, hw.2 a b h, map_zero, sub_zero,
            if_pos rfl, hw.1] at hc
          rw [hc, if_neg ((posC_props_and_sameBlock_trichotomy a b).2.1 h), if_pos h]
          rw [if_pos trivial, if_pos trivial, hw.1 a, hw.1 b]
          push_cast
          rw [zero_add, sub_smul]
        · rw [hw.2 b a h, map_zero, if_neg (fun h' => (posC_props_and_sameBlock_trichotomy b a).2.1 h h'.symm),
            if_neg ((posC_props_and_sameBlock_trichotomy b a).2.2.1 h)]
          simp
      · rw [if_neg hsb, if_neg (fun (h' : a = b) => hsb (h' ▸ sameBlock_refl_real_seminorm_filtration a)),
          if_neg (fun h' => hsb ((posC_props_and_sameBlock_trichotomy a b).1 h'))]
        simp
    have hq : (∑ a, ∑ b, ((if a = b then La a ^ 2 else 0) + (if posC a b then La a - La b else 0) : ℚ))
        = casW La := by
      simp only [casW, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [casK, LinearMap.sum_apply, hterm]
    simp_rw [← Finset.sum_smul]
    congr 1
    rw [hc0, ← hq]
    push_cast
    rfl
  have hBE : ∀ u ∈ B, casK ρ u = ((c0 : ℝ) : ℂ) • u := by
    have hle : B ≤ LinearMap.ker (casK ρ - ((c0 : ℝ) : ℂ) • 1) := by
      refine hBmin _ ?_ ?_
      · rw [LinearMap.mem_ker, LinearMap.sub_apply, hfe]
        simp
      · intro a b hab x hx
        have hsb : sameBlock a b := hsym ((posC_props_and_sameBlock_trichotomy b a).1 hab)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          sub_eq_zero] at hx ⊢
        rw [← Module.End.mul_apply, hcomm a b hsb, Module.End.mul_apply, hx, map_smul]
    intro u hu
    have := hle hu
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at this
    exact this
  let ρ0 : Ix r s → Ix r s → Module.End ℂ B := fun a b =>
    if h : sameBlock a b then (ρ a b).restrict (fun x hx => hBK a b h x hx) else 0
  have hρ0 : ∀ a b, sameBlock a b → ∀ v : B, ((ρ0 a b v : B) : A) = ρ a b v := by
    intro a b h v
    simp only [ρ0, dif_pos h, LinearMap.restrict_apply]
  have hcas0 : casK ρ0 = ((c0 : ℝ) : ℂ) • 1 := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have := casK_intertw (ρ := ρ0) (ρ' := ρ) B.subtype (fun a b h v => hρ0 a b h v) v
    simp only [Submodule.coe_subtype] at this
    rw [this, hBE v v.2]
    simp
  have hadj0 : AdjK ρ0 := by
    intro a b h u v
    rw [Submodule.coe_inner, Submodule.coe_inner, hρ0 a b h, hρ0 b a (hsym h)]
    exact hadj a b h u v
  let ι0 : B →ₗ[ℂ] M := ι ∘ₗ B.subtype
  have hι0 : ∀ a b, sameBlock a b → ∀ v : B, ι0 (ρ0 a b v) = act (Eab a b) (ι0 v) := by
    intro a b h v
    simp only [ι0, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [hρ0 a b h]
    exact hι a b h v
  have hs0 : StarK act (LinearMap.range ι0) c0 := by
    intro t ht x hx hC
    refine hs t ht x ?_ hC
    refine Submodule.span_mono ?_ hx
    rintro y ⟨a, b, hab, v, ⟨w, rfl⟩, rfl⟩
    exact ⟨a, b, hab, ι w, ⟨w, rfl⟩, rfl⟩
  obtain ⟨hi, hii⟩ := cas_bound_gl act hL ρ0 hadj0 c0 hcas0 ι0 hι0 hs0
  set C := casK (units act) with hC
  set L := LinearMap.range ι0 with hLdef
  have hfL : ι f ∈ L := ⟨⟨f, hfB⟩, rfl⟩
  have hGL : genG act (Submodule.span ℂ {ι f}) ≤ genG act L := by
    refine genG_le' ?_ (genG_stable' act L)
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact le_genG' act L hfL
  have hCst : ∀ N : Submodule ℂ M, (∀ W, ∀ x ∈ N, act W x ∈ N) → ∀ x ∈ N, C x ∈ N :=
    fun N hN x hx => casK_mem (fun a b _ y hy => hN _ y hy) hx
  have hCL : ∀ v : B, C (ι0 v) = ((c0 : ℝ) : ℂ) • ι0 v := by
    intro v
    rw [hC, ← casK_intertw (ρ := ρ0) (ρ' := units act) ι0 (fun a b h v => hι0 a b h v) v, hcas0]
    simp
  have hind : ∀ k : ℕ, ∀ y ∈ genG act L, ((C - ((c0 : ℝ) : ℂ) • 1) ^ k) y = 0 → y ∈ L := by
    intro k
    induction k with
    | zero =>
      intro y _ h
      rw [pow_zero, Module.End.one_apply] at h
      rw [h]
      exact L.zero_mem
    | succ k ih =>
      intro y hy h
      have hz : (C - ((c0 : ℝ) : ℂ) • 1) y ∈ genG act L := by
        rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        exact Submodule.sub_mem _ (hCst _ (genG_stable' act L) y hy) (Submodule.smul_mem _ _ hy)
      have := ih _ hz (by rw [← Module.End.mul_apply, ← pow_succ]; exact h)
      refine hi y hy ?_
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at this
      exact this
  let R : Submodule ℂ M :=
    { carrier := {x | ∃ q : Polynomial ℂ, q.eval ((c0 : ℝ) : ℂ) ≠ 0 ∧ Polynomial.aeval C q x = 0}
      add_mem' := by
        rintro x y ⟨p, hp, hpx⟩ ⟨q, hq, hqy⟩
        refine ⟨p * q, by rw [Polynomial.eval_mul]; exact mul_ne_zero hp hq, ?_⟩
        have h1 : Polynomial.aeval C (p * q) x = 0 := by
          rw [mul_comm, map_mul, Module.End.mul_apply, hpx, map_zero]
        have h2 : Polynomial.aeval C (p * q) y = 0 := by
          rw [map_mul, Module.End.mul_apply, hqy, map_zero]
        rw [map_add, h1, h2, add_zero]
      zero_mem' := ⟨1, by simp, by simp⟩
      smul_mem' := by
        rintro a x ⟨q, hq, hqx⟩
        exact ⟨q, hq, by rw [map_smul, hqx, smul_zero]⟩ }
  have hfR : ι f ∉ R := by
    rintro ⟨q, hq, hqf⟩
    have hev : Module.End.HasEigenvector C ((c0 : ℝ) : ℂ) (ι f) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (hCL ⟨f, hfB⟩), h0⟩
    rw [Module.End.aeval_apply_of_hasEigenvector hev] at hqf
    exact hq ((smul_eq_zero.mp hqf).resolve_right h0)
  refine ⟨R, hfR, fun N hNG hNst hNne => ?_⟩
  intro x hx
  obtain ⟨F, hFfd, hxF, hFK⟩ := hii x (hGL (hNG hx))
  have hF'C : ∀ y ∈ F ⊓ N, C y ∈ F ⊓ N := fun y hy => ⟨casK_mem hFK hy.1, hCst N hNst y hy.2⟩
  haveI : FiniteDimensional ℂ (F ⊓ N : Submodule ℂ M) := Submodule.finiteDimensional_of_le inf_le_left
  set Cf : Module.End ℂ (F ⊓ N : Submodule ℂ M) := C.restrict hF'C with hCf
  have hres : ∀ (P : Polynomial ℂ) (v : (F ⊓ N : Submodule ℂ M)),
      ((Polynomial.aeval Cf P v : (F ⊓ N : Submodule ℂ M)) : M) = Polynomial.aeval C P (v : M) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      intro v
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq]
    | monomial n a =>
      intro v
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply,
        Module.End.mul_apply, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
        Submodule.coe_smul, hCf, Module.End.pow_restrict, LinearMap.restrict_apply]
  have hp0 : minpoly ℂ Cf ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite ℂ Cf)
  obtain ⟨q, hpq, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly ℂ Cf) hp0 ((c0 : ℝ) : ℂ)
  have hq : q.eval ((c0 : ℝ) : ℂ) ≠ 0 := fun h => hndvd (Polynomial.dvd_iff_isRoot.mpr h)
  set k := (minpoly ℂ Cf).rootMultiplicity ((c0 : ℝ) : ℂ)
  let xF : (F ⊓ N : Submodule ℂ M) := ⟨x, hxF, hx⟩
  set y := Polynomial.aeval C q x with hy
  have hyN : y ∈ N := by
    rw [hy, show x = (xF : M) from rfl, ← hres q xF]
    exact (Polynomial.aeval Cf q xF).2.2
  have hyk : ((C - ((c0 : ℝ) : ℂ) • 1) ^ k) y = 0 := by
    have h2 : Polynomial.aeval C (minpoly ℂ Cf) x = 0 := by
      rw [show x = (xF : M) from rfl, ← hres _ xF, minpoly.aeval]
      rfl
    rw [hpq, map_mul, Module.End.mul_apply] at h2
    simpa [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] using h2
  have hyL : y ∈ L := hind k y (hGL (hNG hyN)) hyk
  have hy0 : y = 0 := by
    by_contra hyne
    obtain ⟨v, hv⟩ := hyL
    have hWK : KSt ρ (N.comap ι ⊓ B) := by
      intro a b hab u hu
      refine ⟨?_, hBK a b hab u hu.2⟩
      show ι (ρ a b u) ∈ N
      rw [hι a b hab]
      exact hNst _ _ hu.1
    have hvW : (v : A) ∈ N.comap ι ⊓ B := ⟨by
      show ι v ∈ N
      have e0 : ι0 v = ι v := rfl
      rw [← e0, hv]
      exact hyN, v.2⟩
    have hfW : f ∈ N.comap ι ⊓ B := by
      by_contra hfW
      have hbot := hirr _ inf_le_right hWK hfW
      rw [hbot, Submodule.mem_bot] at hvW
      apply hyne
      rw [← hv]
      show ι (v : A) = 0
      rw [hvW, map_zero]
    have hGN : genG act (Submodule.span ℂ {ι f}) ≤ N := by
      refine genG_le' ?_ hNst
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hfW.1
    exact hNne (le_antisymm hNG hGN)
  exact ⟨q, hq, hy0⟩
end PositivityTheory.KReal
