-- Prove2me | solution 1 for Erdos274.CyclotomicBlock.cyclotomic_block_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:32.361347+00:00
-- url     : https://prove2.me/submissions/f2b6ba65-4e9f-4e52-80ca-979c473c32bb

module
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Field.ZMod
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Theorems.hex_eb.hex_1f.Thm_Erdos274_CyclotomicBlock_orderOf_le_of_fixedPoints
public import Theorems.hex_09.hex_84.Thm_Erdos274_CyclotomicBlock_relIndex_sup_normal
public import Theorems.hex_cd.hex_53.Thm_Erdos274_CyclotomicBlock_conj_mem_of_mem_normalizer
public import Theorems.hex_b8.hex_ab.Thm_Erdos274_CyclotomicBlock_exists_conj_mem_of_not_dvd
public import Theorems.hex_9a.hex_c4.Thm_Erdos274_exists_prime_of_minimal_normal_section


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.CyclotomicBlock
open MulAction
open scoped Pointwise
universe u
variable {H : Type u} [Group H]
variable [Finite H]
namespace Erdos274.CyclotomicBlock
theorem _root_.solution [Group.IsSolvable H] {p : ℕ} [Fact p.Prime]
    (hres : IsPResidual p H) {Y : Subgroup H} (hY : Y ≠ ⊤) (hpY : ¬ p ∣ Y.index) :
    ∃ q, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card H ∧ q ^ orderOf (q : ZMod p) ∣ Y.index := by
  classical
  have : Finite (Subgroup H) :=
    Finite.of_injective (fun S : Subgroup H ↦ (S : Set H)) SetLike.coe_injective
  -- `Q`: a Sylow `p`-subgroup of `H`
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  set Q : Subgroup H := (P : Subgroup H) with hQdef
  have hQ : IsPGroup p Q := P.isPGroup'
  have hQidx : ¬ p ∣ Q.index := P.not_dvd_index
  obtain ⟨g, hgx⟩ := exists_conj_mem_of_not_dvd hQ hpY
  -- conjugate `Y` so that it contains `Q`
  set Y₁ := Y.map ((MulAut.conj g : H ≃* H) : H →* H) with hY₁
  have hidx : Y₁.index = Y.index := Subgroup.index_map_equiv Y (MulAut.conj g)
  have hQY : Q ≤ Y₁ := by
    intro x hx
    refine ⟨g⁻¹ * x * g, hgx x hx, ?_⟩
    change g * (g⁻¹ * x * g) * g⁻¹ = x
    group
  have hY₁ : Y₁ ≠ ⊤ := by
    intro h
    apply hY
    rw [← Subgroup.index_eq_one, ← hidx, h, Subgroup.index_top]
  -- `M`: a maximal subgroup above `Y₁`
  obtain ⟨M, hYM, hMmax⟩ := Finite.exists_le_maximal
    (p := fun M : Subgroup H ↦ Y₁ ≤ M ∧ M ≠ ⊤) ⟨le_rfl, hY₁⟩
  obtain ⟨-, hMne⟩ := hMmax.prop
  have hQM : Q ≤ M := hQY.trans hYM
  have hMQ : Q ≤ Subgroup.normalizer (M : Set H) := hQM.trans Subgroup.le_normalizer
  have hMY : M.index ∣ Y.index := hidx ▸ Subgroup.index_dvd_of_le hYM
  -- `N`: the normal core of `M`
  set N := M.normalCore with hNdef
  have hNM : N ≤ M := M.normalCore_le
  -- `V`: minimal among the normal subgroups with `N < V`
  let S : Set (Subgroup H) := {V | V.Normal ∧ N < V}
  have hTS : ⊤ ∈ S := ⟨inferInstance, lt_of_le_of_ne le_top
    (fun h ↦ hMne (top_le_iff.mp (h ▸ hNM)))⟩
  obtain ⟨V, -, hVmin⟩ := (Set.toFinite S).isPWO.exists_le_minimal hTS
  obtain ⟨hVn, hNV⟩ := hVmin.prop
  -- `V/N` is a minimal normal section, hence elementary abelian
  obtain ⟨q, hq, hexpV, hcommV⟩ := exists_prime_of_minimal_normal_section hVn hNV
    fun V' hV'n hNV' hV'V ↦ le_antisymm hV'V (hVmin.2 ⟨hV'n, hNV'⟩ hV'V)
  have : Fact q.Prime := ⟨hq⟩
  have hconjM : ∀ v ∈ V, ∀ d ∈ V ⊓ M, v * d * v⁻¹ ∈ M := by
    intro v hv d hd
    have hvd : ((v : H ⧸ N)) * d = d * v := hcommV v hv d hd.1
    have h : ((v * d * v⁻¹ : H) : H ⧸ N) = d := by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hvd, mul_inv_cancel_right]
    have hn : (v * d * v⁻¹)⁻¹ * d ∈ N := QuotientGroup.eq.mp h
    have e : v * d * v⁻¹ = d * ((v * d * v⁻¹)⁻¹ * d)⁻¹ := by group
    rw [e]
    exact M.mul_mem hd.2 (M.inv_mem (hNM hn))
  -- `M ⊔ V = H`
  have hVM : ¬ V ≤ M := fun h ↦ hNV.not_ge (Subgroup.normal_le_normalCore.mpr h)
  have hsupMV : M ⊔ V = ⊤ := by
    by_contra hne
    exact hVM ((hMmax.2 ⟨hYM.trans le_sup_left, hne⟩ le_sup_left).trans' le_sup_right)
  -- the quotient `A = V/(V ⊓ M)`, of order `[H : M]`
  set D' := (V ⊓ M).subgroupOf V with hD'
  have hD'n : D'.Normal := ⟨fun n hn g ↦ by
    rw [hD', Subgroup.mem_subgroupOf] at hn ⊢
    exact ⟨(g * n * g⁻¹).2, hconjM g g.2 n hn⟩⟩
  have hcardA : Nat.card (V ⧸ D') = M.index := by
    rw [← Subgroup.relIndex_top_right, ← hsupMV, relIndex_sup_normal, inf_comm]
    rfl
  -- the action of `Q` on `A` by conjugation
  have hmapD : ∀ x : Q, D'.map (MulAut.conjNormal (x : H) : V ≃* V).toMonoidHom = D' := by
    intro x
    have hin : ∀ y : Q, ∀ z : V, z ∈ D' → MulAut.conjNormal (y : H) z ∈ D' := by
      intro y z hz
      rw [hD', Subgroup.mem_subgroupOf] at hz ⊢
      rw [MulAut.conjNormal_apply]
      exact ⟨Subgroup.Normal.conj_mem inferInstance _ z.2 _,
        conj_mem_of_mem_normalizer (hMQ y.2) hz.2⟩
    refine le_antisymm ?_ fun z hz ↦ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hin x z hz
    · refine ⟨(MulAut.conjNormal (x : H))⁻¹ z, ?_, by simp⟩
      have := hin x⁻¹ z hz
      simpa using this
  let φ : Q →* MulAut (V ⧸ D') :=
    { toFun := fun x ↦ QuotientGroup.congr D' D' (MulAut.conjNormal (x : H)) (hmapD x)
      map_one' := by
        ext a
        induction a using QuotientGroup.induction_on
        simp [QuotientGroup.congr_mk]
      map_mul' := by
        intro x y
        ext a
        induction a using QuotientGroup.induction_on
        simp only [QuotientGroup.congr_mk, MulAut.mul_apply, Subgroup.coe_mul, map_mul]
        rfl }
  let _ : MulDistribMulAction Q (V ⧸ D') := MulDistribMulAction.compHom _ φ
  have hsmul : ∀ (x : Q) (v : V), x • ((v : V ⧸ D')) =
      ((MulAut.conjNormal (x : H) v : V) : V ⧸ D') := fun x v ↦ rfl
  -- the action is nontrivial: otherwise `Q` lies in the normal core of `M`,
  -- a normal subgroup of `p′`-index, which is then all of `H`
  have hnt : ∃ (x : Q) (a : V ⧸ D'), x • a ≠ a := by
    by_contra hall
    push Not at hall
    have hfix : ∀ x ∈ Q, ∀ v ∈ V, x * v * x⁻¹ * v⁻¹ ∈ M := by
      intro x hx v hv
      have h := hall ⟨x, hx⟩ ((⟨v⁻¹, V.inv_mem hv⟩ : V) : V ⧸ D')
      rw [hsmul, QuotientGroup.eq, hD', Subgroup.mem_subgroupOf] at h
      have h2 := h.2
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply] at h2
      have e : x * v * x⁻¹ * v⁻¹ = (x * v⁻¹ * x⁻¹)⁻¹ * v⁻¹ := by group
      rw [e]
      exact h2
    have hcore : Q ≤ M.normalCore := by
      intro x hx b
      have hb : b ∈ ((M ⊔ V : Subgroup H) : Set H) := hsupMV ▸ Subgroup.mem_top b
      rw [Subgroup.mul_normal M V] at hb
      obtain ⟨m, hm, v, hv, rfl⟩ := hb
      have hvx : v * x * v⁻¹ ∈ M := by
        have e : v * x * v⁻¹ = x * (x⁻¹ * v * x⁻¹⁻¹ * v⁻¹) := by group
        rw [e]
        exact M.mul_mem (hQM hx) (hfix x⁻¹ (Q.inv_mem hx) v hv)
      have e : m * v * x * (m * v)⁻¹ = m * (v * x * v⁻¹) * m⁻¹ := by group
      rw [e]
      exact M.mul_mem (M.mul_mem hm hvx) (M.inv_mem hm)
    have hcore_top : M.normalCore = ⊤ :=
      hres _ inferInstance fun h ↦ hQidx (h.trans (Subgroup.index_dvd_of_le hcore))
    exact hMne (top_le_iff.mp (hcore_top ▸ M.normalCore_le))
  -- `A` is a `q`-group
  have hAq : IsPGroup q (V ⧸ D') := by
    intro a
    induction a using QuotientGroup.induction_on with
    | H v =>
      refine ⟨1, ?_⟩
      rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hD',
        Subgroup.mem_subgroupOf]
      exact ⟨(v ^ q).2, hNM (by simpa using hexpV v v.2)⟩
  obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp hAq
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨x, a, hxa⟩ := hnt
    rw [pow_zero] at hc
    have : Subsingleton (V ⧸ D') := (Nat.card_eq_one_iff_unique.mp hc).1
    exact hxa (Subsingleton.elim _ _)
  have hqM : q ∣ M.index := by
    rw [← hcardA, hc]
    exact dvd_pow_self q hc0
  -- `q ≠ p`, as `[H : M] ∣ [H : Y]`
  have hpq : p ≠ q := fun h ↦ hpY (by rw [h]; exact hqM.trans hMY)
  have hord := orderOf_le_of_fixedPoints hq hpq hQ hc hnt
  refine ⟨q, hq, hpq.symm, hqM.trans M.index_dvd_card, ?_⟩
  calc q ^ orderOf (q : ZMod p) ∣ q ^ c := pow_dvd_pow q hord
    _ = M.index := hc.symm.trans hcardA
    _ ∣ Y.index := hMY
end Erdos274.CyclotomicBlock
