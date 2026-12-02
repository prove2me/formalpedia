-- Prove2me | solution 1 for MinDegST.AddOne.lemma_16_12
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:24:11.113761+00:00
-- url     : https://prove2.me/submissions/0ee5cab2-0acb-438f-8a2f-fcbb0ad9264d

import Mathlib
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_14.hex_aa.Def_MinDegST_AddOne_Molecules

namespace MinDegST.AddOne.Dev.D1612

open MinDegST.AddOne

lemma deg_bot (v : Fin 2) : deg (⊥ : SimpleGraph (Fin 2)) v = 0 := by
  simp [deg]

lemma deg_top_le (v : Fin 2) : deg (⊤ : SimpleGraph (Fin 2)) v ≤ 1 := by
  unfold deg
  calc _ ≤ (Finset.univ.erase v).card := Finset.card_le_card (by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.top_adj] at hw
        simp [Ne.symm hw])
    _ = 1 := by simp [Finset.card_erase_of_mem]

lemma ncomp : numComponents (⊥ : SimpleGraph (Fin 2)) = 2 := by
  unfold numComponents
  have hb : Function.Bijective (fun v : Fin 2 => (⊥ : SimpleGraph (Fin 2)).connectedComponentMk v) := by
    constructor
    · intro a b h
      have := SimpleGraph.ConnectedComponent.eq.mp h
      simpa [SimpleGraph.reachable_bot] using this
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact ⟨v, rfl⟩
  rw [← Nat.card_eq_of_bijective _ hb]
  simp

lemma verts_special (r : Fin 2) :
    (Molecule.special r).verts (⊥ : SimpleGraph (Fin 2)) = {r} := by
  ext v
  simp [Molecule.verts, SimpleGraph.reachable_bot, eq_comm]


def Mol : Finset (Molecule 2) := {Molecule.special 0, Molecule.special 1}

lemma mem_Mol {μ : Molecule 2} : μ ∈ Mol ↔ μ = Molecule.special 0 ∨ μ = Molecule.special 1 := by
  simp [Mol]

lemma theta : ⌈(10 * (2:ℕ) : ℝ) / ((numComponents (⊥ : SimpleGraph (Fin 2)) : ℕ) : ℝ)⌉₊ = 10 := by
  rw [ncomp]; norm_num

lemma decomp : IsThetaDecomp (⊥ : SimpleGraph (Fin 2)) 1 10 Mol := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ hμ; rcases mem_Mol.mp hμ with rfl | rfl <;> trivial
  · intro μ hμ ν hν hne
    rcases mem_Mol.mp hμ with rfl | rfl <;> rcases mem_Mol.mp hν with rfl | rfl <;>
      first | exact absurd rfl hne | (simp [verts_special])
  · intro x y h
    rcases mem_Mol.mp h with h | h <;> cases h
  · intro v _
    refine ⟨v, ?_, SimpleGraph.Reachable.refl _⟩
    fin_cases v <;> simp [Mol]
  · intro r hr
    rw [verts_special]; simp
  · intro r _
    simp [Slack, deg_bot]
  · intro x y h
    rcases mem_Mol.mp h with h | h <;> cases h
  · intro x y h; simp at h

def Reg : Finset (Finset (Fin 2)) := {{0}, {1}}

lemma regions : IsRegionsOf (⊤ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 2)) 1 Mol Reg := by
  refine ⟨fun μ => {{μ.root}}, ?_, ?_⟩
  · intro μ hμ
    have hinit : regionInit 1 (⊥ : SimpleGraph (Fin 2)) (μ.verts ⊥) = {{μ.root}} := by
      rcases mem_Mol.mp hμ with rfl | rfl <;>
        · ext R; simp [regionInit, verts_special, Slack, deg_bot, Molecule.root]
    rw [RegionOutcome, hinit]
    refine ⟨Relation.ReflTransGen.refl, ?_⟩
    rintro ⟨R', x, y, R₁, R₂, h1, h2, hne, -⟩
    simp at h1 h2
    exact hne (h1.trans h2.symm)
  · ext R
    simp only [Reg, Mol, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Molecule.special 0, Or.inl rfl, rfl⟩
      · exact ⟨Molecule.special 1, Or.inr rfl, rfl⟩
    · rintro ⟨μ, (rfl | rfl), rfl⟩
      · left; rfl
      · right; rfl

end MinDegST.AddOne.Dev.D1612

open MinDegST.AddOne MinDegST.AddOne.Dev.D1612 in
theorem solution : ¬ (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) (F : SimpleGraph (Fin n))
    (M : Finset (Molecule n)) (𝓡 : Finset (Finset (Fin n))) (Tstar : SimpleGraph (Fin n)),
    G.Connected → IsSpanningTree G Tstar → (∀ v, deg Tstar v ≤ k) →
    IsForestOf G F → Feasible k F → 2 ≤ numComponents F →
    IsThetaDecomp F k ⌈(10 * n : ℝ) / (numComponents F : ℝ)⌉₊ M →
    IsRegionsOf G F k M 𝓡 →
    ∃ Fgui : SimpleGraph (Fin n), Fgui ≤ Tstar ∧ ∃ Rbad ∈ 𝓡,
      (∀ R ∈ 𝓡, R ≠ Rbad → ∃ x y, Fgui.Adj x y ∧ x ∈ R ∧ y ∉ R) ∧
      ∀ u, (deg Fgui u : ℤ) ≤ (k : ℤ) - 1) := by
  intro h
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have htree : IsSpanningTree (⊤ : SimpleGraph (Fin 2)) ⊤ :=
    ⟨le_rfl, ⟨hconn, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩⟩
  have hM := decomp
  have hM' : IsThetaDecomp (⊥ : SimpleGraph (Fin 2)) 1
      ⌈(10 * (2:ℕ) : ℝ) / ((numComponents (⊥ : SimpleGraph (Fin 2)) : ℕ) : ℝ)⌉₊ Mol := by
    rw [theta]; exact hM
  obtain ⟨Fg, hle, Rb, hRb, hall, hdeg⟩ := h 2 ⊤ 1 ⊥ Mol Reg ⊤ hconn htree deg_top_le
    ⟨bot_le, SimpleGraph.isAcyclic_bot⟩ (fun v => by simp [Feasible, deg_bot])
    (by rw [ncomp]) hM' regions
  have hbot : Fg = ⊥ := by
    ext a b
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hab
    have h1 := hdeg a
    have : 1 ≤ deg Fg a := Finset.card_pos.mpr ⟨b, by simp [hab]⟩
    omega
  subst hbot
  have : ∃ R ∈ Reg, R ≠ Rb := by
    simp only [Reg, Finset.mem_insert, Finset.mem_singleton] at hRb ⊢
    rcases hRb with rfl | rfl
    · exact ⟨{1}, Or.inr rfl, by decide⟩
    · exact ⟨{0}, Or.inl rfl, by decide⟩
  obtain ⟨R, hR, hne⟩ := this
  obtain ⟨x, y, hxy, -, -⟩ := hall R hR hne
  simp at hxy
