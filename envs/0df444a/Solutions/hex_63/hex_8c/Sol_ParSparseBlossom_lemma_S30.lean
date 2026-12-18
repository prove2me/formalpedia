-- Prove2me | solution 1 for ParSparseBlossom.lemma_S30
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-18T07:48:56.058531+00:00
-- url     : https://prove2.me/submissions/ac227209-0c84-40f7-85f4-c459140490d8

import Mathlib
import Definitions.hex_87.hex_76.Def_ParSparseBlossom_ParallelDecoder
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

open ParSparseBlossom
open WGraph

namespace S30cx

universe uu

/-- vertices: 0 = boundary vertex x, 1 = a₁, 2 = c, 3 = a₂ (a path 0-1-2-3) -/
abbrev V4 : Type uu := ULift.{uu} (Fin 4)

def adjR (p q : Fin 4) : Prop := p.val + 1 = q.val ∨ q.val + 1 = p.val

instance : DecidableRel adjR := fun p q => by unfold adjR; infer_instance

def G4 : SimpleGraph V4.{uu} := SimpleGraph.fromRel (fun a b => adjR a.down b.down)

def wf (u v : V4.{uu}) : ℝ := if u.down.val = 0 ∨ v.down.val = 0 then 30 else 50

def w4 : Sym2 V4.{uu} → ℝ := Sym2.lift ⟨wf, fun u v => by unfold wf; simp [or_comm]⟩

def W4 : WGraph V4.{uu} := ⟨G4, w4, {⟨0⟩}⟩

def pot (u : V4.{uu}) : ℝ := ![0, 30, 80, 130] u.down

lemma adj_iff (u v : V4.{uu}) : W4.G.Adj u v ↔ adjR u.down v.down := by
  show (SimpleGraph.fromRel (fun a b : V4.{uu} => adjR a.down b.down)).Adj u v ↔ _
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · unfold adjR at h ⊢; omega
  · intro h
    refine ⟨fun he => ?_, Or.inl h⟩
    subst he; unfold adjR at h; omega

lemma pot_le (a b : V4.{uu}) (h : W4.G.Adj a b) : |pot b - pot a| ≤ W4.w s(a, b) := by
  rw [adj_iff] at h
  have hw : W4.w s(a, b) = wf a b := rfl
  rw [hw]
  unfold pot wf
  generalize a.down = p at h ⊢
  generalize b.down = q at h ⊢
  fin_cases p <;> fin_cases q <;> simp [adjR] at h ⊢ <;> norm_num [abs_of_nonneg, abs_of_nonpos]

lemma walk_lower {u v : V4.{uu}} (p : W4.G.Walk u v) : |pot v - pot u| ≤ W4.walkLength p := by
  induction p with
  | nil => simp [WGraph.walkLength]
  | @cons a b c h q ih =>
    have h1 := pot_le a b h
    have : W4.walkLength (SimpleGraph.Walk.cons h q) = W4.w s(a, b) + W4.walkLength q := by
      simp [WGraph.walkLength, SimpleGraph.Walk.edges_cons]
    rw [this]
    calc |pot c - pot a| = |(pot c - pot b) + (pot b - pot a)| := by ring_nf
      _ ≤ |pot c - pot b| + |pot b - pot a| := abs_add_le _ _
      _ ≤ W4.walkLength q + W4.w s(a, b) := add_le_add ih h1
      _ = W4.w s(a, b) + W4.walkLength q := add_comm _ _

lemma vdist_lower (u v : V4.{uu}) : ENNReal.ofReal |pot v - pot u| ≤ W4.vdist u v := by
  unfold WGraph.vdist
  exact le_iInf (fun p => ENNReal.ofReal_le_ofReal (walk_lower p))

lemma not_DLE (u v : V4.{uu}) (r : ℝ) (hr : r < |pot v - pot u|) : ¬ DLE (W4.vdist u v) r := by
  rintro ⟨hne, hle⟩
  have h1 := vdist_lower u v
  have h2 : (ENNReal.ofReal |pot v - pot u|).toReal ≤ (W4.vdist u v).toReal :=
    ENNReal.toReal_mono hne h1
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  linarith

lemma vdist_le_walk {u v : V4.{uu}} (p : W4.G.Walk u v) :
    W4.vdist u v ≤ ENNReal.ofReal (W4.walkLength p) := iInf_le _ p

lemma DLE_of_walk {u v : V4.{uu}} (p : W4.G.Walk u v) (r : ℝ) (hr0 : 0 ≤ r)
    (hp : W4.walkLength p ≤ r) : DLE (W4.vdist u v) r := by
  have h := vdist_le_walk p
  have hne : W4.vdist u v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine ⟨hne, ?_⟩
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal'] at h2
  have h3 : max (W4.walkLength p) 0 ≤ r := max_le hp hr0
  linarith

def vX : V4.{uu} := ⟨0⟩
def vA : V4.{uu} := ⟨1⟩
def vC : V4.{uu} := ⟨2⟩
def vB : V4.{uu} := ⟨3⟩

lemma adjAC : W4.{uu}.G.Adj vA vC := by rw [adj_iff]; simp [adjR, vA, vC]
lemma adjCB : W4.{uu}.G.Adj vC vB := by rw [adj_iff]; simp [adjR, vB, vC]
lemma adjXA : W4.{uu}.G.Adj vX vA := by rw [adj_iff]; simp [adjR, vA, vX]

def e12 : W4.{uu}.G.edgeSet := ⟨s(vA, vC), (SimpleGraph.mem_edgeSet _).mpr adjAC⟩
def e23 : W4.{uu}.G.edgeSet := ⟨s(vC, vB), (SimpleGraph.mem_edgeSet _).mpr adjCB⟩
def e01 : W4.{uu}.G.edgeSet := ⟨s(vX, vA), (SimpleGraph.mem_edgeSet _).mpr adjXA⟩

def N4 : Set W4.{uu}.G.edgeSet := {e12, e23}

lemma w12 : W4.{uu}.w (e12 : Sym2 V4.{uu}) = 50 := by
  show wf (vA : V4.{uu}) vC = 50; simp [wf, vA, vC]
lemma w23 : W4.{uu}.w (e23 : Sym2 V4.{uu}) = 50 := by
  show wf (vC : V4.{uu}) vB = 50; simp [wf, vB, vC]
lemma w01 : W4.{uu}.w (e01 : Sym2 V4.{uu}) = 30 := by
  show wf (vX : V4.{uu}) vA = 30; simp [wf, vX]

lemma edge_cases (e : W4.{uu}.G.edgeSet) : e = e01 ∨ e = e12 ∨ e = e23 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeSet, adj_iff] at he
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    simp only [e01, e12, e23, Subtype.mk.injEq, vX, vA, vB, vC]
    simp only [Sym2.eq_iff, ULift.up.injEq]
    fin_cases a <;> fin_cases b <;> simp [adjR] at he ⊢

lemma e12_ne_e23 : (e12 : W4.{uu}.G.edgeSet) ≠ e23 := by
  intro h
  have h2 := congrArg Subtype.val h
  simp only [e12, e23, Sym2.eq_iff, vA, vB, vC, ULift.up.injEq] at h2
  omega

lemma wmax_eq : W4.{uu}.wmax = 50 := by
  unfold WGraph.wmax
  have hb : BddAbove (Set.range fun e : W4.{uu}.G.edgeSet => W4.{uu}.w e) :=
    (Set.finite_range _).bddAbove
  haveI : Nonempty W4.{uu}.G.edgeSet := ⟨e12⟩
  apply le_antisymm
  · apply ciSup_le
    intro e
    rcases edge_cases e with rfl | rfl | rfl
    · rw [w01]; norm_num
    · rw [w12]
    · rw [w23]
  · exact le_ciSup_of_le hb e12 (by rw [w12])

lemma vdist_self (a : V4.{uu}) : W4.{uu}.vdist a a = 0 := by
  apply le_antisymm _ (by positivity)
  calc W4.{uu}.vdist a a ≤ ENNReal.ofReal ((W4.{uu}).walkLength (SimpleGraph.Walk.nil : W4.{uu}.G.Walk a a)) :=
        vdist_le_walk _
    _ = 0 := by simp [WGraph.walkLength]

lemma edist_share (e e' : W4.{uu}.G.edgeSet) (hne : e ≠ e') (c : V4.{uu})
    (hc : c ∈ (e : Sym2 V4.{uu})) (hc' : c ∈ (e' : Sym2 V4.{uu})) :
    W4.edist e e' = ENNReal.ofReal ((W4.w e + W4.w e') / 2) := by
  unfold WGraph.edist
  rw [if_neg hne]
  have h0 : (⨅ (v : V4.{uu}) (_ : v ∈ (e : Sym2 V4.{uu})) (v' : V4.{uu}) (_ : v' ∈ (e' : Sym2 V4.{uu})),
      W4.vdist v v') = 0 := by
    apply le_antisymm _ (by positivity)
    calc (⨅ (v : V4.{uu}) (_ : v ∈ (e : Sym2 V4.{uu})) (v' : V4.{uu}) (_ : v' ∈ (e' : Sym2 V4.{uu})),
        W4.vdist v v') ≤ W4.vdist c c := by
          apply iInf_le_of_le c; apply iInf_le_of_le hc; apply iInf_le_of_le c; exact iInf_le_of_le hc' le_rfl
      _ = 0 := vdist_self c
  rw [h0, zero_add]

lemma edist_self (e : W4.{uu}.G.edgeSet) : W4.edist e e = 0 := by
  unfold WGraph.edist; simp

lemma edist_12_23 : W4.{uu}.edist e12 e23 = ENNReal.ofReal 50 := by
  rw [edist_share e12 e23 e12_ne_e23 vC (by simp [e12]) (by simp [e23]), w12, w23]; norm_num

lemma edist_23_12 : W4.{uu}.edist e23 e12 = ENNReal.ofReal 50 := by
  rw [edist_share e23 e12 e12_ne_e23.symm vC (by simp [e23]) (by simp [e12]), w12, w23]; norm_num

lemma DLE_ofReal (a r : ℝ) (ha : 0 ≤ a) : DLE (ENNReal.ofReal a) r ↔ a ≤ r := by
  unfold DLE
  rw [ENNReal.toReal_ofReal ha]
  simp

lemma V4_cases (v : V4.{uu}) : v = vX ∨ v = vA ∨ v = vC ∨ v = vB := by
  obtain ⟨v⟩ := v
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

lemma mem_N4 (e : W4.{uu}.G.edgeSet) : e ∈ N4 ↔ e = e12 ∨ e = e23 := by
  simp [N4]

lemma syn_eq : W4.{uu}.syndrome N4 = {vA, vB} := by
  have hA : {e : W4.{uu}.G.edgeSet | e ∈ N4 ∧ vA ∈ (e : Sym2 V4.{uu})} = {e12} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, mem_N4]
    constructor
    · rintro ⟨h | h, hv⟩
      · exact h
      · subst h; simp [e23, vA, vB, vC] at hv
    · intro h; subst h; simp [e12]
  have hB : {e : W4.{uu}.G.edgeSet | e ∈ N4 ∧ vB ∈ (e : Sym2 V4.{uu})} = {e23} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, mem_N4]
    constructor
    · rintro ⟨h | h, hv⟩
      · subst h; simp [e12, vA, vB, vC] at hv
      · exact h
    · intro h; subst h; simp [e23]
  have hC : {e : W4.{uu}.G.edgeSet | e ∈ N4 ∧ vC ∈ (e : Sym2 V4.{uu})} = {e12, e23} := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, mem_N4]
    constructor
    · rintro ⟨h, _⟩; exact h
    · rintro (h | h) <;> subst h <;> simp [e12, e23]
  have hbd : W4.{uu}.bd = {vX} := rfl
  have hiff : ∀ v : V4.{uu}, v ∈ W4.{uu}.syndrome N4 ↔
      v ∉ W4.{uu}.bd ∧ Odd {e : W4.{uu}.G.edgeSet | e ∈ N4 ∧ v ∈ (e : Sym2 V4.{uu})}.ncard :=
    fun v => Iff.rfl
  ext v
  rw [hiff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases V4_cases v with rfl | rfl | rfl | rfl
  · simp [hbd, vX, vA, vB]
  · rw [hA, Set.ncard_singleton, hbd]; simp [vA, vX]
  · rw [hC, Set.ncard_pair e12_ne_e23, hbd]; simp [vC, vA, vB]
  · rw [hB, Set.ncard_singleton, hbd]; simp [vB, vX]

def dE : ℕ → ℝ := fun k => if k ≤ 1 then 10 else 60
def bE : ℕ → ℝ := fun k => if k ≤ 1 then 200 else 8000 * 16 ^ k
def dV : ℕ → ℝ := fun k => if k ≤ 1 then 1 else 100
def bV : ℕ → ℝ := fun k => if k ≤ 1 then 99 else if k = 2 then 250 else 250 * 16 ^ k

lemma phiSeq_succ (g : ℕ → ℝ → ℝ) (k : ℕ) :
    phiSeq g (k + 2) = phiSeq g (k + 1) - g (k + 1) (phiSeq g (k + 1)) := by
  unfold phiSeq
  have : phiPartial g (k + 2) = phiPartial g (k + 1) + g (k + 1) (1 - phiPartial g (k + 1)) := rfl
  rw [this]; ring

lemma phiSeq_one (g : ℕ → ℝ → ℝ) : phiSeq g 1 = 1 := by
  unfold phiSeq; simp [phiPartial]

lemma phiE_two : phiE 50 dE bE 2 = 1 / 3 := by
  unfold phiE
  rw [phiSeq_succ, phiSeq_one]
  simp only [gE, dE, bE]
  norm_num

lemma gE_bound (j : ℕ) (φ : ℝ) (h1 : 3 / 10 ≤ φ) (h2 : φ ≤ 1) :
    0 ≤ gE 50 dE bE (j + 2) φ ∧ gE 50 dE bE (j + 2) φ ≤ 1 / (100 * 2 ^ (j + 1)) := by
  have hj : ¬ (j + 2 ≤ 1) := by omega
  simp only [gE, dE, bE, hj, if_false]
  have h16 : (1:ℝ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
  have h2j : (2:ℝ) ^ j ≤ 16 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have hpow : (16:ℝ) ^ (j + 2) = 256 * 16 ^ j := by rw [pow_add]; norm_num; ring
  have hpow2 : (2:ℝ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  rw [hpow, hpow2]
  have hden : 0 < (φ + 1) * (60 + 50) + φ * (8000 * (256 * 16 ^ j) - 50) := by nlinarith
  constructor
  · apply div_nonneg (by nlinarith) hden.le
  · rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 16 ^ j)]

lemma phiE_bounds (j : ℕ) : 1 / 3 - 1 / 100 + 1 / (100 * 2 ^ j) ≤ phiE 50 dE bE (j + 2) ∧
    phiE 50 dE bE (j + 2) ≤ 1 / 3 := by
  induction j with
  | zero => rw [phiE_two]; norm_num
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hpos : (0:ℝ) < 1 / (100 * 2 ^ j) := by positivity
    have hφ1 : 3 / 10 ≤ phiE 50 dE bE (j + 2) := by linarith
    have hφ2 : phiE 50 dE bE (j + 2) ≤ 1 := by linarith
    obtain ⟨g1, g2⟩ := gE_bound j _ hφ1 hφ2
    have hrec : phiE 50 dE bE (j + 1 + 2) = phiE 50 dE bE (j + 2) - gE 50 dE bE (j + 2) (phiE 50 dE bE (j + 2)) := by
      unfold phiE; rw [show j + 1 + 2 = (j + 1) + 2 by ring, phiSeq_succ]
    rw [hrec]
    have e2 : (1:ℝ) / (100 * 2 ^ (j + 1)) = 1 / (100 * 2 ^ j) / 2 := by
      rw [pow_succ]; field_simp
    constructor
    · rw [e2] at g2 ⊢; linarith
    · linarith

lemma phiV_two : phiV dV bV 2 = 98 / 101 := by
  unfold phiV
  rw [phiSeq_succ, phiSeq_one]
  simp only [gV, dV, bV]
  norm_num

lemma phiV_three : phiV dV bV 3 = 1101 / 3737 := by
  have h : phiV dV bV 3 = phiV dV bV 2 - gV dV bV 2 (phiV dV bV 2) := by
    unfold phiV; rw [show (3:ℕ) = 1 + 2 by rfl, phiSeq_succ]
  rw [h, phiV_two]
  simp only [gV, dV, bV]
  norm_num

lemma gV_bound (j : ℕ) (φ : ℝ) (h1 : 1 / 4 ≤ φ) (h2 : φ ≤ 1) :
    0 ≤ gV dV bV (j + 3) φ ∧ gV dV bV (j + 3) φ ≤ 1 / (100 * 2 ^ (j + 1)) := by
  have hj : ¬ (j + 3 ≤ 1) := by omega
  have hj2 : j + 3 ≠ 2 := by omega
  simp only [gV, dV, bV, hj, hj2, if_false]
  have h16 : (1:ℝ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
  have h2j : (2:ℝ) ^ j ≤ 16 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have hpow : (16:ℝ) ^ (j + 3) = 4096 * 16 ^ j := by rw [pow_add]; norm_num; ring
  have hpow2 : (2:ℝ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  rw [hpow, hpow2]
  have hden : 0 < (φ + 1) * 100 + φ * (250 * (4096 * 16 ^ j)) := by nlinarith
  constructor
  · apply div_nonneg (by nlinarith) hden.le
  · rw [div_le_div_iff₀ hden (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 16 ^ j)]

lemma phiV_bounds (j : ℕ) : 1101 / 3737 - 1 / 100 + 1 / (100 * 2 ^ j) ≤ phiV dV bV (j + 3) ∧
    phiV dV bV (j + 3) ≤ 1101 / 3737 := by
  induction j with
  | zero => rw [phiV_three]; norm_num
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hpos : (0:ℝ) < 1 / (100 * 2 ^ j) := by positivity
    have hφ1 : 1 / 4 ≤ phiV dV bV (j + 3) := by linarith
    have hφ2 : phiV dV bV (j + 3) ≤ 1 := by linarith
    obtain ⟨g1, g2⟩ := gV_bound j _ hφ1 hφ2
    have hrec : phiV dV bV (j + 1 + 3) = phiV dV bV (j + 3) - gV dV bV (j + 3) (phiV dV bV (j + 3)) := by
      unfold phiV; rw [show j + 1 + 3 = (j + 2) + 2 by ring, phiSeq_succ]
    rw [hrec]
    have e2 : (1:ℝ) / (100 * 2 ^ (j + 1)) = 1 / (100 * 2 ^ j) / 2 := by
      rw [pow_succ]; field_simp
    constructor
    · rw [e2] at g2 ⊢; linarith
    · linarith

lemma scaleE : ScaleSeq dE bE := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · norm_num [dE, bE]
    · have h1 : ¬ (k ≤ 1) := by omega
      have h2 : ¬ (k + 1 ≤ 1) := by omega
      simp only [dE, bE, h1, h2, if_false]
      refine ⟨le_rfl, ?_⟩
      rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 16) k]
  · rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · norm_num [dE, bE]
    · have h1 : ¬ (k ≤ 1) := by omega
      simp only [dE, bE, h1, if_false]
      have : (1:ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
      constructor <;> nlinarith

lemma scaleV : ScaleSeq dV bV := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
    · norm_num [dV, bV]
    · norm_num [dV, bV]
    · have h1 : ¬ (k ≤ 1) := by omega
      have h2 : ¬ (k + 1 ≤ 1) := by omega
      have h3 : k ≠ 2 := by omega
      have h4 : k + 1 ≠ 2 := by omega
      simp only [dV, bV, h1, h2, h3, h4, if_false]
      refine ⟨le_rfl, ?_⟩
      rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 16) k]
  · rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
    · norm_num [dV, bV]
    · norm_num [dV, bV]
    · have h1 : ¬ (k ≤ 1) := by omega
      have h3 : k ≠ 2 := by omega
      simp only [dV, bV, h1, h3, if_false]
      have : (1:ℝ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
      constructor <;> nlinarith

lemma condE : CondS22 W4.{uu}.wmax dE bE := by
  rw [wmax_eq]
  intro k hk
  rcases Nat.lt_or_ge k 2 with h | h
  · have hk1 : k = 1 := by omega
    subst hk1
    have : phiE 50 dE bE 1 = 1 := by unfold phiE; exact phiSeq_one _
    rw [this]
    simp only [dE, bE]
    norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    obtain ⟨b1, _⟩ := phiE_bounds j
    have hj : ¬ (j + 2 ≤ 1) := by omega
    have hpos : (0:ℝ) < 1 / (100 * 2 ^ j) := by positivity
    simp only [dE, bE, hj, if_false]
    have h16 : (1:ℝ) ≤ 16 ^ (j + 2) := one_le_pow₀ (by norm_num)
    have hd : 0 < 8000 * 16 ^ (j + 2) - (50:ℝ) := by nlinarith
    constructor
    · positivity
    · rw [div_lt_iff₀ hd]
      nlinarith

lemma condV : CondS26 dV bV := by
  intro k hk
  rcases Nat.lt_or_ge k 3 with h | h
  · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have : phiV dV bV 1 = 1 := by unfold phiV; exact phiSeq_one _
      rw [this]; simp only [dV, bV]; norm_num
    · rw [phiV_two]; simp only [dV, bV]; norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    obtain ⟨b1, _⟩ := phiV_bounds j
    have hj : ¬ (j + 3 ≤ 1) := by omega
    have hj2 : j + 3 ≠ 2 := by omega
    have hpos : (0:ℝ) < 1 / (100 * 2 ^ j) := by positivity
    simp only [dV, bV, hj, hj2, if_false]
    have h16 : (4096:ℝ) ≤ 16 ^ (j + 3) := by
      rw [pow_add]; have : (1:ℝ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
      norm_num; nlinarith
    have hφ : 1 / 4 ≤ phiV dV bV (j + 3) := by linarith
    constructor
    · positivity
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h16 (by linarith : (0:ℝ) ≤ phiV dV bV (j + 3))]

lemma DLE_edist_iff (r : ℝ) : DLE (W4.{uu}.edist e12 e23) r ↔ 50 ≤ r := by
  rw [edist_12_23, DLE_ofReal 50 r (by norm_num)]

lemma DLE_edist_iff' (r : ℝ) : DLE (W4.{uu}.edist e23 e12) r ↔ 50 ≤ r := by
  rw [edist_23_12, DLE_ofReal 50 r (by norm_num)]

lemma mem_N4' {e : W4.{uu}.G.edgeSet} (h : e ∈ N4) : e = e12 ∨ e = e23 := (mem_N4 e).mp h

/-- the only nonempty `(d, b)_E`-cluster inside `N4` with `b ≥ 50` is `N4`, if any -/
lemma cluster_N4 (d b : ℝ) (hb : 50 ≤ b) (C' : Set W4.{uu}.G.edgeSet)
    (hC : W4.EIsCluster N4 d b C') (e : W4.{uu}.G.edgeSet) (he : e ∈ C') :
    e12 ∈ C' ∧ e23 ∈ C' := by
  obtain ⟨hsub, _, hsep⟩ := hC
  by_contra hcon
  rcases mem_N4' (hsub he) with rfl | rfl
  · have h23 : e23 ∉ C' := fun h => hcon ⟨he, h⟩
    exact hsep e23 ⟨by simp [N4], h23⟩ e12 he ((DLE_edist_iff' b).mpr hb)
  · have h12 : e12 ∉ C' := fun h => hcon ⟨h, he⟩
    exact hsep e12 ⟨by simp [N4], h12⟩ e23 he ((DLE_edist_iff b).mpr hb)

lemma not_clustered_L1 (e : W4.{uu}.G.edgeSet) : ¬ W4.EClustered N4 (dE 1) (bE 1) e := by
  rintro ⟨C', hC, he⟩
  have hb : (50:ℝ) ≤ bE 1 := by norm_num [bE]
  obtain ⟨h12, h23⟩ := cluster_N4 _ _ hb C' hC e he
  have := hC.2.1 e12 h12 e23 h23
  rw [DLE_edist_iff] at this
  norm_num [dE] at this

lemma eResid_two : W4.{uu}.eResid dE bE N4 2 = N4 := by
  show W4.eResid dE bE N4 1 \ {e | W4.EClustered (W4.eResid dE bE N4 1) (dE 1) (bE 1) e} = N4
  have h1 : W4.{uu}.eResid dE bE N4 1 = N4 := rfl
  rw [h1]
  ext e
  simp only [Set.mem_diff, Set.mem_setOf_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, not_clustered_L1 e⟩⟩

lemma N4_cluster_L2 : W4.{uu}.EIsCluster N4 (dE 2) (bE 2) N4 := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro e he e' he'
    rcases mem_N4' he with rfl | rfl <;> rcases mem_N4' he' with rfl | rfl
    · rw [edist_self]; exact ⟨ENNReal.zero_ne_top, by norm_num [dE]⟩
    · rw [DLE_edist_iff]; norm_num [dE]
    · rw [DLE_edist_iff']; norm_num [dE]
    · rw [edist_self]; exact ⟨ENNReal.zero_ne_top, by norm_num [dE]⟩
  · intro e he; simp at he

lemma eResid_three : W4.{uu}.eResid dE bE N4 3 = ∅ := by
  show W4.eResid dE bE N4 2 \ {e | W4.EClustered (W4.eResid dE bE N4 2) (dE 2) (bE 2) e} = ∅
  rw [eResid_two]
  ext e
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro he
  exact ⟨N4, N4_cluster_L2, he⟩

lemma eResid_ge3 (k : ℕ) : W4.{uu}.eResid dE bE N4 (k + 3) = ∅ := by
  induction k with
  | zero => exact eResid_three
  | succ k ih =>
    show W4.eResid dE bE N4 (k + 3) \ _ = ∅
    rw [ih]; exact Set.empty_diff _

lemma errCluster_iff (k : ℕ) (C' : Set W4.{uu}.G.edgeSet) :
    W4.IsErrCluster dE bE N4 k C' → k = 2 ∧ C' = N4 := by
  rintro ⟨hk, ⟨e, he⟩, hC⟩
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · exact absurd ⟨C', hC, he⟩ (not_clustered_L1 e)
  · rw [eResid_two] at hC
    have hb : (50:ℝ) ≤ bE 2 := by norm_num [bE]
    obtain ⟨h12, h23⟩ := cluster_N4 _ _ hb C' hC e he
    refine ⟨rfl, ?_⟩
    apply Set.Subset.antisymm hC.1
    intro x hx
    rcases mem_N4' hx with rfl | rfl
    · exact h12
    · exact h23
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    rw [eResid_ge3] at hC
    exact absurd (hC.1 he) (Set.notMem_empty e)

lemma endpts_N4 : W4.{uu}.endpts N4 = {vA, vC, vB} := by
  ext v
  unfold WGraph.endpts
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, he, hv⟩
    rcases mem_N4' he with rfl | rfl
    · simp [e12] at hv; tauto
    · simp [e23] at hv; tauto
  · rintro (rfl | rfl | rfl)
    · exact ⟨e12, by simp [N4], by simp [e12]⟩
    · exact ⟨e12, by simp [N4], by simp [e12]⟩
    · exact ⟨e23, by simp [N4], by simp [e23]⟩

lemma assocP_N4 : W4.{uu}.assocP (W4.syndrome N4) N4 = {vA, vB} := by
  unfold WGraph.assocP
  rw [endpts_N4, syn_eq]
  have hbd : W4.{uu}.bd = {vX} := rfl
  rw [hbd]
  ext v
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases V4_cases v with rfl | rfl | rfl | rfl <;> simp [vX, vA, vB, vC]

lemma hatD_two : W4.{uu}.hatD dE bE (W4.syndrome N4) N4 2 = {vA, vB} := by
  unfold WGraph.hatD
  rw [eResid_two]
  exact assocP_N4

def walkAB : W4.{uu}.G.Walk vA vB := SimpleGraph.Walk.cons adjAC (SimpleGraph.Walk.cons adjCB SimpleGraph.Walk.nil)
def walkBA : W4.{uu}.G.Walk vB vA := SimpleGraph.Walk.cons adjCB.symm (SimpleGraph.Walk.cons adjAC.symm SimpleGraph.Walk.nil)
def walkAX : W4.{uu}.G.Walk vA vX := SimpleGraph.Walk.cons adjXA.symm SimpleGraph.Walk.nil

lemma len_AB : W4.{uu}.walkLength walkAB = 100 := by
  simp only [WGraph.walkLength, walkAB, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 : W4.{uu}.w s(vA, vC) = 50 := w12
  have h2 : W4.{uu}.w s(vC, vB) = 50 := w23
  rw [h1, h2]; norm_num

lemma len_BA : W4.{uu}.walkLength walkBA = 100 := by
  simp only [WGraph.walkLength, walkBA, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 : W4.{uu}.w s(vB, vC) = 50 := by rw [Sym2.eq_swap]; exact w23
  have h2 : W4.{uu}.w s(vC, vA) = 50 := by rw [Sym2.eq_swap]; exact w12
  rw [h1, h2]; norm_num

lemma len_AX : W4.{uu}.walkLength walkAX = 30 := by
  simp only [WGraph.walkLength, walkAX, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 : W4.{uu}.w s(vA, vX) = 30 := by rw [Sym2.eq_swap]; exact w01
  rw [h1]; norm_num

lemma hP_holds : ∀ k C', W4.{uu}.IsErrCluster dE bE N4 k C' →
    W4.VIsCluster (W4.hatD dE bE (W4.syndrome N4) N4 k) (dV k) (bV k) (W4.assocP (W4.syndrome N4) C') := by
  intro k C' hC
  obtain ⟨rfl, rfl⟩ := errCluster_iff k C' hC
  rw [hatD_two, assocP_N4]
  refine ⟨le_rfl, ?_, ?_⟩
  · intro u hu v hv
    have hdv : dV 2 = 100 := by norm_num [dV]
    rw [hdv]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rw [vdist_self]; exact ⟨ENNReal.zero_ne_top, by norm_num⟩
    · exact DLE_of_walk walkAB 100 (by norm_num) (by rw [len_AB])
    · exact DLE_of_walk walkBA 100 (by norm_num) (by rw [len_BA])
    · rw [vdist_self]; exact ⟨ENNReal.zero_ne_top, by norm_num⟩
  · intro u hu; simp at hu

lemma eqv_trivial {R : Set V4.{uu}} {b : ℝ} (h : ∀ u v, W4.{uu}.Touch R b u v → u = v)
    {u v : V4.{uu}} (hr : Relation.EqvGen (W4.{uu}.Touch R b) u v) : u = v := by
  induction hr with
  | rel x y hxy => exact h x y hxy
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma comp_singleton {R : Set V4.{uu}} {b : ℝ} (h : ∀ u v, W4.{uu}.Touch R b u v → u = v)
    {K : Set V4.{uu}} (hK : K ∈ W4.{uu}.touchComponents R b) : ∃ u ∈ R, K = {u} := by
  obtain ⟨u, hu, rfl⟩ := hK
  refine ⟨u, hu, ?_⟩
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hv⟩; exact (eqv_trivial h hv).symm
  · rintro rfl; exact ⟨hu, Relation.EqvGen.refl _⟩

lemma pot_vals : pot (vA : V4.{uu}) = 30 ∧ pot (vB : V4.{uu}) = 130 ∧ pot (vX : V4.{uu}) = 0 := by
  simp [pot, vA, vB, vX]

lemma notDLE_AB (r : ℝ) (hr : r < 100) : ¬ DLE (W4.{uu}.vdist vA vB) r := by
  apply not_DLE; obtain ⟨h1, h2, _⟩ := pot_vals.{uu}; rw [h1, h2]; norm_num [abs_of_pos]; linarith
lemma notDLE_BA (r : ℝ) (hr : r < 100) : ¬ DLE (W4.{uu}.vdist vB vA) r := by
  apply not_DLE; obtain ⟨h1, h2, _⟩ := pot_vals.{uu}; rw [h1, h2]; norm_num [abs_of_neg]; linarith
lemma notDLE_BX (r : ℝ) (hr : r < 130) : ¬ DLE (W4.{uu}.vdist vB vX) r := by
  apply not_DLE; obtain ⟨_, h2, h3⟩ := pot_vals.{uu}; rw [h2, h3]; norm_num [abs_of_neg]; linarith

lemma touch_L1 : ∀ u v, W4.{uu}.Touch (W4.syndrome N4) (bV 1) u v → u = v := by
  rintro u v ⟨hu, hv, hd⟩
  rw [syn_eq] at hu hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  have hb : bV 1 = 99 := by norm_num [bV]
  rw [hb] at hd
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rfl
  · exact absurd hd (notDLE_AB 99 (by norm_num))
  · exact absurd hd (notDLE_BA 99 (by norm_num))
  · rfl

lemma procB_L1 : W4.{uu}.procCluster {vB} (bV 1) = {vB} := by
  unfold WGraph.procCluster
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro (h | ⟨hx, v, hv, hd⟩)
    · exact h
    · have hx' : x = vX := hx
      subst hx'
      subst hv
      exact absurd hd (notDLE_BX _ (by norm_num [bV]))
  · intro h; exact Or.inl h

lemma procB_L2 : W4.{uu}.procCluster {vB} (bV 2) = {vB} := by
  unfold WGraph.procCluster
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro (h | ⟨hx, v, hv, hd⟩)
    · exact h
    · have hx' : x = vX := hx
      subst hx'
      subst hv
      exact absurd hd (notDLE_BX _ (by norm_num [bV]))
  · intro h; exact Or.inl h

lemma vB_ne_vX : (vB : V4.{uu}) ≠ vX := by simp [vB, vX]
lemma vA_ne_vB : (vA : V4.{uu}) ≠ vB := by simp [vB, vA]

lemma notAccepted_B (d b : ℝ) (hp : W4.{uu}.procCluster {vB} b = {vB}) :
    ¬ W4.{uu}.Accepted (W4.syndrome N4) {vB} d b := by
  rintro ⟨_, hpar⟩
  unfold WGraph.ParityOK at hpar
  rw [hp] at hpar
  rcases hpar with ⟨x, hx1, hx2⟩ | hev
  · rw [Set.mem_singleton_iff] at hx1
    subst hx1
    exact vB_ne_vX hx2
  · have : ({vB} ∩ W4.{uu}.syndrome N4 : Set V4.{uu}) = {vB} := by
      rw [syn_eq]; ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨h, _⟩; exact h
      · intro h; exact ⟨h, Or.inr h⟩
    rw [this, Set.ncard_singleton] at hev
    exact (Nat.not_even_one) hev

lemma accepted_A : W4.{uu}.Accepted (W4.syndrome N4) {vA} (dV 1) (bV 1) := by
  constructor
  · intro u hu v hv
    rw [Set.mem_singleton_iff] at hu hv
    subst hu; subst hv
    rw [vdist_self]; exact ⟨ENNReal.zero_ne_top, by norm_num [dV]⟩
  · left
    refine ⟨vX, ?_, rfl⟩
    unfold WGraph.procCluster
    right
    refine ⟨rfl, vA, rfl, ?_⟩
    exact DLE_of_walk walkAX _ (by norm_num [bV]) (by rw [len_AX]; norm_num [bV])

lemma procA_sub : W4.{uu}.procCluster {vA} (bV 1) ⊆ {vA, vX} := by
  intro x hx
  unfold WGraph.procCluster at hx
  rcases hx with h | ⟨hb, _⟩
  · exact Or.inl h
  · exact Or.inr hb

lemma resid_two : W4.{uu}.alg1Resid dV bV (W4.syndrome N4) 2 = {vB} := by
  show W4.alg1Resid dV bV (W4.syndrome N4) 1 \ ⋃₀ {K | K ∈ W4.touchComponents
    (W4.alg1Resid dV bV (W4.syndrome N4) 1) (bV 1) ∧ W4.Accepted (W4.syndrome N4) K (dV 1) (bV 1)} = {vB}
  have h1 : W4.{uu}.alg1Resid dV bV (W4.syndrome N4) 1 = W4.syndrome N4 := rfl
  rw [h1]
  have hcomp : ({vA} : Set V4.{uu}) ∈ W4.touchComponents (W4.syndrome N4) (bV 1) := by
    refine ⟨vA, by rw [syn_eq]; simp, ?_⟩
    ext v
    simp only [Set.mem_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro rfl; exact ⟨by rw [syn_eq]; simp, Relation.EqvGen.refl _⟩
    · rintro ⟨_, hv⟩; exact (eqv_trivial touch_L1 hv).symm
  ext x
  constructor
  · intro hx
    obtain ⟨hxD, hxn⟩ := hx
    rw [syn_eq] at hxD
    rcases hxD with rfl | hxB
    · exact absurd ⟨{vA}, ⟨hcomp, accepted_A⟩, rfl⟩ hxn
    · exact hxB
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨by rw [syn_eq]; simp, ?_⟩
    rintro ⟨K, ⟨hK, hacc⟩, hBK⟩
    obtain ⟨u, hu, rfl⟩ := comp_singleton touch_L1 hK
    rw [Set.mem_singleton_iff] at hBK
    subst hBK
    exact notAccepted_B _ _ procB_L1 hacc

lemma touch_L2 : ∀ u v, W4.{uu}.Touch {vB} (bV 2) u v → u = v := by
  rintro u v ⟨hu, hv, _⟩
  rw [Set.mem_singleton_iff] at hu hv
  rw [hu, hv]

end S30cx

open S30cx in
theorem solution : ¬ (∀ {V : Type} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (dE bE dV bV : ℕ → ℝ) (hscE : ScaleSeq dE bE) (hscV : ScaleSeq dV bV)
    (hS22 : CondS22 W.wmax dE bE) (hS26 : CondS26 dV bV) (N : Set W.G.edgeSet)
    (hP : ∀ k C, W.IsErrCluster dE bE N k C →
      W.VIsCluster (W.hatD dE bE (W.syndrome N) N k) (dV k) (bV k) (W.assocP (W.syndrome N) C))
    (k : ℕ) (C : Set W.G.edgeSet) (hC : W.IsErrCluster dE bE N k C),
    (∃ Ix : Set (ℕ × Set V),
      (∀ p ∈ Ix, 1 ≤ p.1 ∧ p.1 ≤ k ∧ p.2 ∈ W.alg1Clusters dV bV (W.syndrome N) p.1) ∧
      W.assocP (W.syndrome N) C ∩ W.syndrome N = ⋃ p ∈ Ix, p.2 ∩ W.syndrome N ∧
      (∀ p ∈ Ix, ∀ q ∈ Ix, p ≠ q → Disjoint (p.2 ∩ W.syndrome N) (q.2 ∩ W.syndrome N))) ∧
    (∀ v ∈ W.assocP (W.syndrome N) C ∩ W.syndrome N, ∃ k' C', 1 ≤ k' ∧ k' ≤ k ∧
      C' ∈ W.alg1Clusters dV bV (W.syndrome N) k' ∧ v ∈ C')) := by
  intro h
  have hpos : W4.PosWeights := by
    intro e _
    induction e using Sym2.ind with
    | h a b =>
      show 0 < wf a b
      unfold wf
      split_ifs <;> norm_num
  have hC : W4.IsErrCluster dE bE N4 2 N4 :=
    ⟨by norm_num, ⟨e12, by simp [N4]⟩, by rw [eResid_two]; exact N4_cluster_L2⟩
  obtain ⟨_, h2⟩ := h W4 hpos dE bE dV bV scaleE scaleV condE condV N4 hP_holds 2 N4 hC
  have hv : vB ∈ W4.assocP (W4.syndrome N4) N4 ∩ W4.syndrome N4 := by
    rw [assocP_N4, syn_eq]; simp
  obtain ⟨k', C', hk1, hk2, hC', hvC'⟩ := h2 vB hv
  rcases (show k' = 1 ∨ k' = 2 by omega) with rfl | rfl
  · obtain ⟨_, K, hK, hacc, rfl⟩ := hC'
    have hK' : K ∈ W4.touchComponents (W4.syndrome N4) (bV 1) := hK
    obtain ⟨u, hu, rfl⟩ := comp_singleton touch_L1 hK'
    rw [syn_eq] at hu
    rcases hu with rfl | hu
    · have h3 := procA_sub hvC'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h3
      rcases h3 with h3 | h3
      · exact vA_ne_vB h3.symm
      · exact vB_ne_vX h3
    · rw [Set.mem_singleton_iff] at hu
      subst hu
      exact notAccepted_B _ _ procB_L1 hacc
  · obtain ⟨_, K, hK, hacc, rfl⟩ := hC'
    rw [resid_two] at hK
    obtain ⟨u, hu, rfl⟩ := comp_singleton touch_L2 hK
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact notAccepted_B _ _ procB_L2 hacc
