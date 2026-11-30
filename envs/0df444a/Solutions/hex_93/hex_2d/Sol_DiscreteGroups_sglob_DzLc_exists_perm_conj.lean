-- Prove2me | solution 1 for DiscreteGroups.sglob.DzLc.exists_perm_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:12:07.253447+00:00
-- url     : https://prove2.me/submissions/10ec4b04-eafe-45e5-bdf0-88f27b8a8420

import Mathlib
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_cd.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcPerm
import Theorems.hex_bf.hex_f8.Thm_DiscreteGroups_sglob_DzLc_exists_cut
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_74.hex_7c.Thm_GlobalTheory_FiniteGL_mem_unipRadical
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_SmGL_mem_unipRad
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk



set_option autoImplicit false
noncomputable section
open Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzLc
variable {F : Type} [Field F] {N : ℕ}
namespace DiscreteGroups.sglob.DzLc
theorem _root_.solution {s : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N)
    (he : GlobalTheory.SmGL.unipRad F e ≠ ⊥) :
    ∃ (Q : GL (Fin N) F) (a : ℕ), 0 < a ∧ a < N ∧
      ∀ x ∈ GlobalTheory.FiniteGL.unipRadical F (GlobalTheory.FiniteGL.twoBlocks N a), Q * x * Q⁻¹ ∈ GlobalTheory.SmGL.unipRad F e := by
  classical
  obtain ⟨β, hβ⟩ : ∃ β : Fin N → ℕ, β = fun x => ((GlobalTheory.SmGL.blk e x : Fin s) : ℕ) := ⟨_, rfl⟩
  have hβe : ∀ c (i : Fin (d c)), β (e ⟨c, i⟩) = c := fun c i => by subst hβ; simp
  obtain ⟨x0, y0, hxy⟩ : ∃ x y, β x ≠ β y := by
    by_contra hcon
    push Not at hcon
    apply he
    refine (Subgroup.eq_bot_iff_forall _).2 fun u hu => ?_
    obtain ⟨-, hdiag⟩ := GlobalTheory.SmGL.mem_unipRad.1 hu
    refine Matrix.GeneralLinearGroup.ext fun x y => ?_
    obtain ⟨⟨c, i⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨c', j⟩, rfl⟩ := e.surjective y
    have hcc : c = c' := by
      have := hcon (e ⟨c, i⟩) (e ⟨c', j⟩)
      rw [hβe, hβe] at this
      exact Fin.ext this
    subst hcc
    rw [hdiag c i j]
    simp [Matrix.one_apply, e.injective.eq_iff]
  obtain ⟨ν, hν⟩ : ∃ ν : Equiv.Perm (Fin N), ν = Tuple.sort β := ⟨_, rfl⟩
  have hmono : Monotone (β ∘ ν) := hν ▸ Tuple.monotone_sort β
  obtain ⟨a, ha0, haN, hcut⟩ := exists_cut (β ∘ ν) hmono
    ⟨ν.symm x0, ν.symm y0, by simpa using hxy⟩
  have h12 : (ν.symm.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) F) * ν.toPEquiv.toMatrix = 1 := by
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext u v
    simp [PEquiv.toMatrix_apply, Matrix.one_apply]
  have h21 : (ν.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) F) * ν.symm.toPEquiv.toMatrix = 1 := by
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext u v
    simp [PEquiv.toMatrix_apply, Matrix.one_apply]
  let Q : GL (Fin N) F := ⟨_, _, h12, h21⟩
  have hQ : ∀ X : GL (Fin N) F, ∀ u v, ((Q * X * Q⁻¹ : GL (Fin N) F) : Matrix (Fin N) (Fin N) F) u v =
      (X : Matrix (Fin N) (Fin N) F) (ν.symm u) (ν.symm v) := by
    intro X u v
    show (((ν.symm.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) F) * (X : Matrix (Fin N) (Fin N) F) *
      ν.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) F)) u v = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    simp
  refine ⟨Q, a, ha0, haN, fun x hx => ?_⟩
  have hxe := GlobalTheory.FiniteGL.mem_unipRadical.1 hx
  have key : ∀ p q : Fin N, (x : Matrix (Fin N) (Fin N) F) p q ≠ (1 : Matrix (Fin N) (Fin N) F) p q →
      β (ν p) < β (ν q) := by
    intro p q hpq
    by_cases hp : (p : ℕ) < a
    · by_cases hq : a ≤ (q : ℕ)
      · exact hcut p q hp hq
      · exfalso
        apply hpq
        have h := hxe p q (by unfold GlobalTheory.FiniteGL.twoBlocks; split_ifs <;> omega)
        rw [Matrix.sub_apply, sub_eq_zero] at h
        exact h
    · exfalso
      apply hpq
      have h := hxe p q (by unfold GlobalTheory.FiniteGL.twoBlocks; split_ifs <;> omega)
      rw [Matrix.sub_apply, sub_eq_zero] at h
      exact h
  refine GlobalTheory.SmGL.mem_unipRad.2 ⟨GlobalTheory.SmGL.mem_parab.2 fun u v huv => ?_, fun c i j => ?_⟩
  · rw [hQ x u v]
    have hne : u ≠ v := fun h => by subst h; exact lt_irrefl _ huv
    have h1 : (1 : Matrix (Fin N) (Fin N) F) (ν.symm u) (ν.symm v) = 0 :=
      Matrix.one_apply_ne fun h => hne (ν.symm.injective h)
    by_contra hc
    have h2 := key (ν.symm u) (ν.symm v) (by rw [h1]; exact hc)
    simp only [Equiv.apply_symm_apply] at h2
    have h3 : β v < β u := by rw [hβ]; exact huv
    exact lt_asymm h2 h3
  · rw [hQ x]
    by_cases hij : i = j
    · subst hij
      have h := hxe (ν.symm (e ⟨c, i⟩)) (ν.symm (e ⟨c, i⟩)) le_rfl
      rw [Matrix.sub_apply, sub_eq_zero, Matrix.one_apply_eq] at h
      rw [h, Matrix.one_apply_eq]
    · have hne : e ⟨c, i⟩ ≠ e ⟨c, j⟩ := fun h => hij (by simpa using e.injective h)
      rw [Matrix.one_apply_ne hij]
      by_contra hc
      have h2 := key _ _ (by rwa [Matrix.one_apply_ne (fun h => hne (ν.symm.injective h))])
      simp only [Equiv.apply_symm_apply] at h2
      rw [hβe, hβe] at h2
      exact lt_irrefl _ h2
end DiscreteGroups.sglob.DzLc
