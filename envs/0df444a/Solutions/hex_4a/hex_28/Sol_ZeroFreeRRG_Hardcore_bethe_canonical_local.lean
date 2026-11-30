-- Prove2me | solution 1 for ZeroFreeRRG.Hardcore.bethe_canonical_local
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:52:38.722774+00:00
-- url     : https://prove2.me/submissions/6dabb645-1849-49eb-b9a1-9e289660249c

-- Proved automatically by prove2me-at-weekly-reset (https://github.com/sattath/prove2me-at-weekly-reset), an unattended Claude Code agent.
import Mathlib
import Definitions.hex_f3.hex_a1.Def_AFIsingKS_Matching
import Definitions.hex_5b.hex_59.Def_AFIsingKS_toGraph
import Definitions.hex_f7.hex_bc.Def_ZeroFreeRRG_Hardcore_Kernels
import Definitions.hex_3d.hex_a1.Def_ZeroFreeRRG_Hardcore_Models
import Definitions.hex_be.hex_2b.Def_ZeroFreeRRG_Hardcore_ConfigModel

open scoped Classical
open AFIsingKS
open ZeroFreeRRG.Hardcore

lemma bc_code_inj {n d : ℕ} (x y : Fin n × Fin d) (h : halfEdgeCode x = halfEdgeCode y) :
    x = y := by
  unfold halfEdgeCode at h
  have hx := x.2.isLt
  have hy := y.2.isLt
  have h1 : (x.1 : ℕ) = y.1 := by
    rcases lt_trichotomy (x.1 : ℕ) y.1 with hl | he | hg
    · have : ((x.1 : ℕ) + 1) * d ≤ (y.1 : ℕ) * d := Nat.mul_le_mul_right _ hl
      rw [Nat.add_mul, one_mul] at this
      linarith
    · exact he
    · have : ((y.1 : ℕ) + 1) * d ≤ (x.1 : ℕ) * d := Nat.mul_le_mul_right _ hg
      rw [Nat.add_mul, one_mul] at this
      linarith
  have h2 : (x.2 : ℕ) = y.2 := by rw [h1] at h; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

lemma bc_mem_reps {n d : ℕ} (M : Matching n d) (x : Fin n × Fin d) :
    x ∈ edgeReps M ↔ halfEdgeCode x < halfEdgeCode (M.1 x) := by
  simp [edgeReps]

lemma bc_not_mem {n d : ℕ} (M : Matching n d) (x : Fin n × Fin d) (hx : x ∉ edgeReps M) :
    M.1 x ∈ edgeReps M := by
  rw [bc_mem_reps] at hx ⊢
  rw [OAI.MatchingSmoothing.Pairing.partner_partner]
  have hne : halfEdgeCode x ≠ halfEdgeCode (M.1 x) := fun h =>
    OAI.MatchingSmoothing.Pairing.partner_ne M x (bc_code_inj _ _ h).symm
  omega

lemma bc_not_both {n d : ℕ} (M : Matching n d) (x : Fin n × Fin d) (hx : x ∈ edgeReps M)
    (hy : M.1 x ∈ edgeReps M) : False := by
  rw [bc_mem_reps] at hx hy
  rw [OAI.MatchingSmoothing.Pairing.partner_partner] at hy
  omega

lemma bc_pair {n d : ℕ} (M : Matching n d) (f : Fin n × Fin d → ℂ) :
    ∏ x ∈ edgeReps M, (f x * f (M.1 x)) = ∏ x, f x := by
  rw [Finset.prod_mul_distrib]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun x => halfEdgeCode x < halfEdgeCode (M.1 x))]
  congr 1
  apply Finset.prod_nbij' (fun x => M.1 x) (fun x => M.1 x)
  · intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h => ?_⟩
    exact bc_not_both M x hx (by rw [bc_mem_reps]; exact h)
  · intro x hx
    rw [Finset.mem_filter] at hx
    have hx' : x ∉ edgeReps M := by
      rw [bc_mem_reps]; exact hx.2
    exact bc_not_mem M x hx'
  · intro x _; simp
  · intro x _; simp
  · intro x _; simp

lemma bc_weight_factor (m : Model) (z : ℂ) {n d : ℕ} (M : Matching n d) (σ : Fin n → m.Spin)
    (g : m.Spin → ℂ) (h : m.Spin → m.Spin → ℂ) (hM : ∀ a b, m.M z a b = g a * g b * h a b) :
    weight m z M σ = (∏ v, m.pi z (σ v) * g (σ v) ^ d) *
      ∏ x ∈ edgeReps M, h (σ x.1) (σ (M.1 x).1) := by
  unfold weight
  simp_rw [hM]
  rw [Finset.prod_mul_distrib, bc_pair M (fun x => g (σ x.1)), Finset.prod_mul_distrib]
  rw [Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma bc_ne_of_far (t R : ℝ) (z : ℂ) (hz : z ∈ Metric.closedBall (t : ℂ) R) (w : ℝ)
    (hw : R < |w - t|) : z ≠ (w : ℂ) := by
  intro h
  subst h
  rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hz
  linarith

lemma bc_indep_iff {n d : ℕ} (M : Matching n d) (hM : IsSimpleM M) (S : Fin n → Prop) :
    (∀ x ∈ edgeReps M, ¬ (S x.1 ∧ S (M.1 x).1)) ↔ (toGraph M).IsIndepSet {v | S v} := by
  constructor
  · intro H u hu v hv huv hadj
    simp only [Set.mem_setOf_eq] at hu hv
    unfold toGraph at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    obtain ⟨-, ⟨x, hx1, hx2⟩ | ⟨x, hx1, hx2⟩⟩ := hadj
    · by_cases hxE : x ∈ edgeReps M
      · exact H x hxE ⟨hx1 ▸ hu, hx2 ▸ hv⟩
      · have := H _ (bc_not_mem M x hxE)
        simp only [OAI.MatchingSmoothing.Pairing.partner_partner] at this
        exact this ⟨hx2 ▸ hv, hx1 ▸ hu⟩
    · by_cases hxE : x ∈ edgeReps M
      · exact H x hxE ⟨hx1 ▸ hv, hx2 ▸ hu⟩
      · have := H _ (bc_not_mem M x hxE)
        simp only [OAI.MatchingSmoothing.Pairing.partner_partner] at this
        exact this ⟨hx2 ▸ hu, hx1 ▸ hv⟩
  · intro H x _ ⟨h1, h2⟩
    have hne : x.1 ≠ (M.1 x).1 := fun h => hM.1 x h.symm
    apply H (show x.1 ∈ {v | S v} from h1) (show (M.1 x).1 ∈ {v | S v} from h2) hne
    unfold toGraph
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl ⟨x, rfl, rfl⟩⟩

lemma hardcore_case (d : ℕ) (hd : 3 ≤ d) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℂ → ℂ,
      (∀ z ∈ Metric.closedBall (t : ℂ) R, C z ≠ 0) ∧
      ∀ n : ℕ, ∀ M : Matching n d, IsSimpleM M →
        ∀ z ∈ Metric.closedBall (t : ℂ) R,
          Model.hardcore.Zgraph d (toGraph M) z = (C z) ^ n * normZ Model.hardcore z M := by
  set R : ℝ := min t (1 / 2 - t) / 2 with hR
  have hRpos : 0 < R := by
    have : 0 < min t (1 / 2 - t) := lt_min ht0 (by linarith)
    rw [hR]; linarith
  have hRt : R < t := by
    have : min t (1 / 2 - t) ≤ t := min_le_left _ _
    rw [hR]; linarith
  have hRt2 : R < 1 / 2 - t := by
    have : min t (1 / 2 - t) ≤ 1 / 2 - t := min_le_right _ _
    rw [hR]; linarith
  have facts : ∀ z ∈ Metric.closedBall (t : ℂ) R, z ≠ 0 ∧ 1 - z ≠ 0 ∧ 1 - 2 * z ≠ 0 := by
    intro z hz
    refine ⟨?_, ?_, ?_⟩
    · have := bc_ne_of_far t R z hz 0 (by rw [abs_sub_comm, sub_zero, abs_of_pos ht0]; exact hRt)
      simpa using this
    · have := bc_ne_of_far t R z hz 1 (by rw [abs_of_pos (by linarith)]; linarith)
      intro h; apply this; push_cast; linear_combination -h
    · have := bc_ne_of_far t R z hz (1 / 2) (by rw [abs_of_pos (by linarith)]; linarith)
      intro h; apply this; push_cast; linear_combination -h / 2
  let s : ℂ → ℂ := fun z => (1 - 2 * z) ^ (((2 : ℕ) : ℂ)⁻¹)
  have hs : ∀ z, s z ^ 2 = 1 - 2 * z := fun z => Complex.cpow_nat_inv_pow _ (by norm_num)
  refine ⟨R, hRpos, fun z => ((1 - z) * (s z / (1 - z)) ^ d)⁻¹, ?_, ?_⟩
  · intro z hz
    obtain ⟨-, h1, h2⟩ := facts z hz
    have hs0 : s z ≠ 0 := by intro h; apply h2; rw [← hs z, h]; ring
    simp [h1, hs0]
  · intro n M hM z hz
    obtain ⟨h0, h1, h2⟩ := facts z hz
    have hs0 : s z ≠ 0 := by intro h; apply h2; rw [← hs z, h]; ring
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    set C0 : ℂ := (1 - z) * (s z / (1 - z)) ^ (k + 1) with hC0
    have hC0ne : C0 ≠ 0 := by simp [hC0, h1, hs0]
    let g : Model.hardcore.Spin → ℂ := fun a : Fin 2 => if a = 1 then (s z)⁻¹ else s z / (1 - z)
    let h : Model.hardcore.Spin → Model.hardcore.Spin → ℂ :=
      fun a b : Fin 2 => if a = 1 ∧ b = 1 then 0 else 1
    have h2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    have hpi : ∀ a : Fin 2, Model.hardcore.pi z a = if a = 1 then z else 1 - z := by
      intro a
      show (∑ j : Fin 2, Model.hardcore.P z a j) = _
      fin_cases a <;> simp [Model.P, Fin.sum_univ_two] <;> ring
    have hMk : ∀ a b, Model.hardcore.M z a b = g a * g b * h a b := by
      intro a b
      change Fin 2 at a b
      show Model.hardcore.P z a b / (Model.hardcore.pi z a * Model.hardcore.pi z b) = _
      rw [hpi, hpi]
      fin_cases a <;> fin_cases b <;>
        simp [Model.P, g, h]
      all_goals (try field_simp)
      all_goals first | ring1 | linear_combination (-2) * hs z | linear_combination hs z |
          linear_combination 2 * hs z | linear_combination (-1) * hs z
    have hv : ∀ a : Fin 2, Model.hardcore.pi z a * g a ^ (k + 1) =
        C0 * (if a = 1 then lam (k + 1) z else 1) := by
      intro a
      rw [hpi]
      rcases h2 a with rfl | rfl
      · simp [g, hC0]
      · simp only [g, hC0, lam, ↓reduceIte, Nat.add_sub_cancel]
        rw [← hs z, div_pow, ← pow_mul]
        have h1k : (1 - z) ^ (k + 1) = (1 - z) ^ k * (1 - z) := pow_succ _ _
        rw [h1k]
        simp only [inv_pow]
        field_simp
        ring
    have hw : ∀ σ : Fin n → Fin 2, ((C0)⁻¹) ^ n * weight Model.hardcore z M σ =
        if (toGraph M).IsIndepSet ↑(Finset.univ.filter (fun v => σ v = 1)) then
          lam (k + 1) z ^ (Finset.univ.filter (fun v => σ v = 1)).card else 0 := by
      intro σ
      rw [bc_weight_factor Model.hardcore z M σ g h hMk]
      have e1 : (∏ v, Model.hardcore.pi z (σ v) * g (σ v) ^ (k + 1)) =
          C0 ^ n * lam (k + 1) z ^ (Finset.univ.filter (fun v => σ v = 1)).card := by
        simp_rw [hv, Finset.prod_mul_distrib, Finset.prod_ite]
        simp [Finset.prod_const]
      have e2 : (∏ x ∈ edgeReps M, h (σ x.1) (σ (M.1 x).1)) =
          if (toGraph M).IsIndepSet ↑(Finset.univ.filter (fun v => σ v = 1)) then 1 else 0 := by
        have : (toGraph M).IsIndepSet ↑(Finset.univ.filter (fun v => σ v = 1)) ↔
            ∀ x ∈ edgeReps M, ¬ (σ x.1 = 1 ∧ σ (M.1 x).1 = 1) := by
          rw [bc_indep_iff M hM (fun v => σ v = 1)]
          simp
        rw [if_congr this rfl rfl]
        split_ifs with hI
        · apply Finset.prod_eq_one
          intro x hx
          have := hI x hx
          simp only [h]
          rw [if_neg this]
        · push_neg at hI
          obtain ⟨x, hx, hx1, hx2⟩ := hI
          apply Finset.prod_eq_zero hx
          simp only [h]
          rw [if_pos ⟨hx1, hx2⟩]
      rw [e1, e2]
      split_ifs
      · rw [mul_one, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hC0ne, one_pow, one_mul]
      · simp
    -- assemble
    let E : (Fin n → Fin 2) ≃ Finset (Fin n) :=
      { toFun := fun σ => Finset.univ.filter (fun v => σ v = 1)
        invFun := fun I v => if v ∈ I then 1 else 0
        left_inv := by
          intro σ; funext v
          rcases h2 (σ v) with h | h <;> simp [h]
        right_inv := by
          intro I; ext v
          by_cases hv : v ∈ I <;> simp [hv] }
    show hardcoreZfug (toGraph M) (lam (k + 1) z) =
      C0⁻¹ ^ n * ∑ σ : Fin n → Model.hardcore.Spin, weight Model.hardcore z M σ
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Finset.sum_congr rfl (fun σ _ => (hw σ).symm))
    unfold hardcoreZfug
    rw [Finset.sum_filter]
    symm
    apply Fintype.sum_equiv E
    intro σ
    simp only [E, Equiv.coe_fn_mk]

lemma bc_mono_card {n d q : ℕ} (M : Matching n d) (hM : IsSimpleM M) (σ : Fin n → Fin q)
    (p : Fin n × Fin d → Prop) {inst : DecidablePred p} (hp : ∀ x, p x ↔ σ x.1 = σ (M.1 x).1) :
    ((edgeReps M).filter p).card = monoEdges (toGraph M) σ := by
  unfold monoEdges
  apply Finset.card_bij (fun x _ => s(x.1, (M.1 x).1))
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      unfold toGraph
      rw [SimpleGraph.fromRel_adj]
      exact ⟨fun h => hM.1 x h.symm, Or.inl ⟨x, rfl, rfl⟩⟩
    · simpa using (hp x).mp hx.2
  · intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hM.2 x y h1 h2
    · have : x = M.1 y := hM.2 x (M.1 y) h1
        (by rw [OAI.MatchingSmoothing.Pairing.partner_partner]; exact h2)
      exfalso
      apply bc_not_both M y hy.1
      rw [← this]; exact hx.1
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨he1, he2⟩ := he
    revert he1 he2
    refine Sym2.ind (fun u v => ?_) e
    intro he1 he2
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he1
    unfold toGraph at he1
    rw [SimpleGraph.fromRel_adj] at he1
    simp only [Sym2.lift_mk] at he2
    obtain ⟨-, ⟨x, hx1, hx2⟩ | ⟨x, hx1, hx2⟩⟩ := he1
    · by_cases hxE : x ∈ edgeReps M
      · exact ⟨x, Finset.mem_filter.mpr ⟨hxE, (hp x).mpr (by rw [hx1, hx2]; exact he2)⟩, by rw [hx1, hx2]⟩
      · refine ⟨M.1 x, Finset.mem_filter.mpr ⟨bc_not_mem M x hxE, ?_⟩, ?_⟩
        · rw [hp]; simp only [OAI.MatchingSmoothing.Pairing.partner_partner]; rw [hx1, hx2]
          exact he2.symm
        · simp only [OAI.MatchingSmoothing.Pairing.partner_partner]; rw [hx1, hx2]
          exact Sym2.eq_swap
    · by_cases hxE : x ∈ edgeReps M
      · refine ⟨x, Finset.mem_filter.mpr ⟨hxE, (hp x).mpr (by rw [hx1, hx2]; exact he2.symm)⟩, ?_⟩
        rw [hx1, hx2]; exact Sym2.eq_swap
      · refine ⟨M.1 x, Finset.mem_filter.mpr ⟨bc_not_mem M x hxE, ?_⟩, ?_⟩
        · rw [hp]; simp only [OAI.MatchingSmoothing.Pairing.partner_partner]; rw [hx1, hx2]
          exact he2
        · simp only [OAI.MatchingSmoothing.Pairing.partner_partner]; rw [hx1, hx2]

lemma potts_case (q : ℕ) (hq : 2 ≤ q) (d : ℕ) (hd : 3 ≤ d) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℂ → ℂ,
      (∀ z ∈ Metric.closedBall (t : ℂ) R, C z ≠ 0) ∧
      ∀ n : ℕ, ∀ M : Matching n d, IsSimpleM M →
        ∀ z ∈ Metric.closedBall (t : ℂ) R,
          (Model.potts q).Zgraph d (toGraph M) z = (C z) ^ n * normZ (Model.potts q) z M := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqne : (q : ℂ) ≠ 0 := by
    have : (q : ℂ) = ((q : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_ne_zero]; linarith
  have facts : ∀ z ∈ Metric.closedBall (t : ℂ) (1 / 2), (q : ℂ) - 1 + z ≠ 0 := by
    intro z hz h
    have := bc_ne_of_far t (1 / 2) z hz (1 - q)
      (by rw [abs_of_neg (by linarith)]; linarith)
    apply this; push_cast; linear_combination h
  let r : ℂ → ℂ := fun z => (((q : ℂ) - 1 + z) / q) ^ (((2 : ℕ) : ℂ)⁻¹)
  have hr : ∀ z, r z ^ 2 = ((q : ℂ) - 1 + z) / q := fun z => Complex.cpow_nat_inv_pow _ (by norm_num)
  have hr0 : ∀ z ∈ Metric.closedBall (t : ℂ) (1 / 2), r z ≠ 0 := by
    intro z hz h
    have h2 := hr z
    rw [h] at h2
    have : ((q : ℂ) - 1 + z) / q ≠ 0 := div_ne_zero (facts z hz) hqne
    apply this; rw [← h2]; ring
  refine ⟨1 / 2, by norm_num, fun z => (q : ℂ) * r z ^ d, ?_, ?_⟩
  · intro z hz
    exact mul_ne_zero hqne (pow_ne_zero _ (hr0 z hz))
  · intro n M hM z hz
    have hf := facts z hz
    have hrz := hr0 z hz
    have hpi : ∀ a : (Model.potts q).Spin, (Model.potts q).pi z a = 1 / q := by
      intro a
      show (∑ j : (Model.potts q).Spin, (Model.potts q).P z a j) = _
      simp only [Model.P]
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single a (fun b _ hb => if_neg (Ne.symm hb))
        (fun h => absurd (Finset.mem_univ a) h), if_pos rfl]
      have hcard : Fintype.card (Model.potts q).Spin = q := by
        rw [Fintype.card_eq_nat_card]; show Nat.card (Fin q) = q; simp
      simp [hcard]
      field_simp
      ring
    let g : (Model.potts q).Spin → ℂ := fun _ => (r z)⁻¹
    let h : (Model.potts q).Spin → (Model.potts q).Spin → ℂ :=
      fun a b => if a = b then z else 1
    have hrr : (r z)⁻¹ * (r z)⁻¹ = (q : ℂ) / ((q : ℂ) - 1 + z) := by
      rw [← mul_inv, ← sq, hr, inv_div]
    have hMk : ∀ a b, (Model.potts q).M z a b = g a * g b * h a b := by
      intro a b
      show (Model.potts q).P z a b / ((Model.potts q).pi z a * (Model.potts q).pi z b) = _
      rw [hpi, hpi]
      simp only [g, h]
      rw [hrr]
      simp only [Model.P]
      by_cases hab : a = b
      · rw [if_pos hab, if_pos hab]
        field_simp
        ring
      · rw [if_neg hab, if_neg hab, add_zero]
        field_simp
    have hw : ∀ σ : Fin n → (Model.potts q).Spin,
        ((q : ℂ) * r z ^ d) ^ n * weight (Model.potts q) z M σ =
        z ^ monoEdges (q := q) (toGraph M) σ := by
      intro σ
      rw [bc_weight_factor (Model.potts q) z M σ g h hMk]
      simp only [g, h, hpi]
      have this : (q : ℂ) * r z ^ d * (1 / q * (r z)⁻¹ ^ d) = 1 := by
        rw [show (q : ℂ) * r z ^ d * (1 / q * (r z)⁻¹ ^ d) = (q * (1 / q)) * (r z * (r z)⁻¹) ^ d by
          ring, mul_one_div_cancel hqne, mul_inv_cancel₀ hrz, one_pow, one_mul]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const z]
      have hc := bc_mono_card M hM σ (fun x => σ x.1 = σ (M.1 x).1) (inst := fun x => inferInstance)
        (fun x => Iff.rfl)
      refine Eq.trans ?_ (congrArg (fun k => z ^ k) hc)
      beta_reduce
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← mul_assoc, ← mul_pow, this, one_pow, one_mul]
    show pottsZ q (toGraph M) z =
      ((q : ℂ) * r z ^ d) ^ n * ∑ σ : Fin n → (Model.potts q).Spin, weight (Model.potts q) z M σ
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Finset.sum_congr rfl (fun σ _ => (hw σ).symm))
    unfold pottsZ
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

theorem solution (m : Model) (hm : m.Valid) (d : ℕ) (hd : 3 ≤ d) (t : ℝ)
    (ht : m.Nontrivial t) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℂ → ℂ,
      (∀ z ∈ Metric.closedBall (t : ℂ) R, C z ≠ 0) ∧
      ∀ n : ℕ, ∀ M : Matching n d, IsSimpleM M →
        ∀ z ∈ Metric.closedBall (t : ℂ) R,
          m.Zgraph d (toGraph M) z = (C z) ^ n * normZ m z M := by
  cases m with
  | hardcore => exact hardcore_case d hd t ht.1 ht.2
  | potts q => exact potts_case q hm d hd t ht.1 ht.2
