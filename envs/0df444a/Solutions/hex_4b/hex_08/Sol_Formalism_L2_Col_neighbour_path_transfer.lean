-- Prove2me | solution 1 for Formalism.L2.Col.neighbour_path_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:34:57.573164+00:00
-- url     : https://prove2.me/submissions/2e4d418a-753a-4fdd-8172-c10cb55c885a

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Theorems.hex_d8.hex_7d.Thm_Formalism_L2_Col_second_iso_quotient_equiv
import Theorems.hex_91.hex_4f.Thm_Formalism_L2_Col_mem_of_smul_mem_of_add_eq_one
import Theorems.hex_1a.hex_f6.Thm_Formalism_L2_Col_conjPrime_ne_conjPrime
import Theorems.hex_4b.hex_75.Thm_Formalism_L2_Col_ne_conjPrime_symm
import Theorems.hex_bb.hex_1b.Thm_Formalism_L2_Col_neighbour_inf_eq_sup
import Theorems.hex_a4.hex_6f.Thm_Formalism_L2_Col_smul_mem_ideal_smul_comm
import Theorems.hex_27.hex_ec.Thm_Formalism_L2_Col_IsHeckeNbr_eq_glue
import Theorems.hex_13.hex_a8.Thm_Formalism_L2_Col_exists_heckeNbr_ker
import Theorems.hex_b7.hex_ed.Thm_Formalism_L2_Col_isHeckeNbr_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {P Q : HeightOneSpectrum (𝓞 E)} (hneQ : conjPrime₂ Q ≠ Q) (hQP : Q ≠ P) (hQP' : Q ≠ conjPrime₂ P)
    {i j : ℕ} {N e M : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N) (huN : IsUnimodular (hStd E n) N)
    (huM : IsUnimodular (hStd E n) M) (h1 : IsHeckeNbr P.asIdeal i N e) (h2 : IsHeckeNbr Q.asIdeal j e M) :
    ∃ e' : Submodule (𝓞 E) (Sp E n), Submodule.IsLattice E e' ∧ IsUnimodular (hStd E n) e' ∧
      IsHeckeNbr Q.asIdeal j N e' ∧ (∀ R : HeightOneSpectrum (𝓞 E), R ≠ Q → R ≠ conjPrime₂ Q → SameAt R N e') ∧
      IsHeckeNbr P.asIdeal i e' M := by
  have hQbP := conjPrime_ne_conjPrime hQP
  have hPQb := ne_conjPrime_symm hQP'
  have hB : e ⊓ N = (M ⊓ N) ⊔ (conjPrime₂ P).asIdeal • N := neighbour_inf_eq_sup hQP' hQbP h1 h2
  obtain ⟨hPe, hPbN, ⟨ψ1⟩⟩ := (isHeckeNbr_iff P i N e).1 h1
  obtain ⟨hQM, hQbe, ⟨ψ2⟩⟩ := (isHeckeNbr_iff Q j e M).1 h2
  set B := e ⊓ N with hBdef
  have hMNe : M ⊓ N ≤ e := fun x hx => by
    have : x ∈ B := by rw [hB]; exact Submodule.mem_sup_left hx
    exact this.1
  set B' := (M ⊓ N) ⊔ (conjPrime₂ Q).asIdeal • N with hB'def
  have hB'N : B' ≤ N := sup_le inf_le_right Submodule.smul_le_right
  have hF1 : N ≤ B ⊔ B' := by
    intro y hy
    obtain ⟨a, ha, b, hb, hab⟩ := exists_coprime (Ne.symm hQbP)
    refine mem_of_smul_mem_of_add_eq_one hab (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [hB]
      exact Submodule.mem_sup_right (Submodule.smul_mem_smul ha hy)
    · exact Submodule.mem_sup_right (Submodule.smul_mem_smul hb hy)
  have hF2 : e ≤ B ⊔ M := by
    intro y hy
    obtain ⟨a, ha, b, hb, hab⟩ := exists_coprime hPQb
    exact mem_of_smul_mem_of_add_eq_one hab (Submodule.mem_sup_left ⟨e.smul_mem a hy, hPe (Submodule.smul_mem_smul ha hy)⟩)
      (Submodule.mem_sup_right (hQbe (Submodule.smul_mem_smul hb hy)))
  have hF3' : (conjPrime₂ Q).asIdeal • N ⊓ e ≤ M := by
    rintro y ⟨hyQ, hye⟩
    obtain ⟨a, ha, b, hb, hab⟩ := exists_coprime hQbP
    refine mem_of_smul_mem_of_add_eq_one hab (hQbe (Submodule.smul_mem_smul ha hye)) ?_
    exact hQbe (Submodule.smul_mono le_rfl hPbN (smul_mem_ideal_smul_comm hb hyQ))
  have hF3 : B' ⊓ B = M ⊓ B := by
    apply le_antisymm
    · rintro y ⟨hyB', hyB⟩
      refine ⟨?_, hyB⟩
      obtain ⟨m, hm, q, hq, rfl⟩ := Submodule.mem_sup.1 hyB'
      have hqe : q ∈ e := by
        have := e.sub_mem hyB.1 (hMNe hm)
        rwa [add_sub_cancel_left] at this
      exact M.add_mem hm.1 (hF3' ⟨hq, hqe⟩)
    · rintro y ⟨hyM, hyB⟩
      exact ⟨Submodule.mem_sup_left ⟨hyM, hyB.2⟩, hyB⟩
  have hF4 : M ⊓ B' = M ⊓ B := by
    apply le_antisymm
    · rintro y ⟨hyM, hyB'⟩
      exact ⟨hyM, hMNe ⟨hyM, hB'N hyB'⟩, hB'N hyB'⟩
    · rintro y ⟨hyM, hyB⟩
      exact ⟨hyM, Submodule.mem_sup_left ⟨hyM, hyB.2⟩⟩
  obtain ⟨χ1⟩ := second_iso_quotient_equiv N B B' inf_le_right hF1
  obtain ⟨χ2⟩ := second_iso_quotient_equiv e B M inf_le_left hF2
  have hc : (B' ⊓ B).comap B.subtype = (M ⊓ B).comap B.subtype := by rw [hF3]
  let ψ : (N ⧸ (B' ⊓ N).comap N.subtype) ≃ₗ[𝓞 E] (Fin j → 𝓞 E ⧸ (conjPrime₂ Q).asIdeal) :=
    χ1.symm.trans ((Submodule.quotEquivOfEq _ _ hc).trans (χ2.trans ψ2))
  let φ : N →ₗ[𝓞 E] (Fin j → 𝓞 E ⧸ (conjPrime₂ Q).asIdeal) := ψ.toLinearMap ∘ₗ ((B' ⊓ N).comap N.subtype).mkQ
  have hφ : Function.Surjective φ := ψ.surjective.comp (Submodule.mkQ_surjective _)
  have hker : LinearMap.ker φ = (B' ⊓ N).comap N.subtype := by
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  obtain ⟨e', hl', hu', hnb', hsame', hinf'⟩ := exists_heckeNbr_ker hN huN Q hneQ φ hφ
  have hinf : e' ⊓ N = B' := by
    rw [hinf', hker, Submodule.map_comap_subtype]
    exact le_antisymm (fun x hx => hx.2.1) (fun x hx => ⟨hB'N hx, hx, hB'N hx⟩)
  obtain ⟨hQe', -, -⟩ := (isHeckeNbr_iff Q j N e').1 hnb'
  have hG1a : (conjPrime₂ P).asIdeal • B' ≤ M := by
    rw [Submodule.smul_le]
    intro r hr y hy
    obtain ⟨m, hm, q, hq, rfl⟩ := Submodule.mem_sup.1 hy
    rw [smul_add]
    exact M.add_mem (M.smul_mem r hm.1) (hQbe (Submodule.smul_mono le_rfl hPbN (smul_mem_ideal_smul_comm hr hq)))
  have hPQM : (P.asIdeal * Q.asIdeal) • M ≤ B' := by
    rw [Submodule.mul_smul]
    intro x hx
    exact Submodule.mem_sup_left ⟨(Submodule.smul_le_right.trans Submodule.smul_le_right) hx,
      hPe (Submodule.smul_mono le_rfl hQM hx)⟩
  have hG1 : (conjPrime₂ P).asIdeal • e' ≤ M := by
    have hg := IsHeckeNbr.eq_glue hN huN hu' Q hneQ hnb'
    rw [hinf] at hg
    rw [hg, Submodule.smul_sup]
    refine sup_le hG1a ?_
    rw [Submodule.smul_le]
    intro r hr v hv
    refine Submodule.smul_induction_on hv (fun s hs u hu => ?_) (fun x y hx hy => ?_)
    · rw [smul_smul]
      exact conj_smul_dual_mem huM hPQM
        (by rw [map_mul]; exact Ideal.mul_mem_mul ((mem_conjP P r).1 hr) ((mem_conjP Q s).1 hs)) hu
    · rw [smul_add]
      exact M.add_mem hx hy
  have hG2 : P.asIdeal • M ≤ e' := by
    rw [Submodule.smul_le]
    intro p hp u hu
    refine conj_smul_dual_mem hu' hG1 (by rw [mem_conjP, cO_cO]; exact hp) ?_
    rw [show dual (hStd E n) M = M from huM]
    exact hu
  have hG3 : e' ≤ B' ⊔ M := by
    intro y hy
    obtain ⟨a, ha, b, hb, hab⟩ := exists_coprime hQP'
    refine mem_of_smul_mem_of_add_eq_one hab (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (hG1 (Submodule.smul_mem_smul hb hy)))
    rw [← hinf]
    exact ⟨e'.smul_mem a hy, hQe' (Submodule.smul_mem_smul ha hy)⟩
  have hB'e' : B' ≤ e' := by
    rw [← hinf]
    exact inf_le_left
  obtain ⟨χ3⟩ := second_iso_quotient_equiv e' B' M hB'e' hG3
  obtain ⟨χ4⟩ := second_iso_quotient_equiv N B' B hB'N (by rw [sup_comm]; exact hF1)
  have hc2 : (M ⊓ B').comap B'.subtype = (B ⊓ B').comap B'.subtype := by rw [hF4, inf_comm B B', hF3]
  have hc3 : (B ⊓ N).comap N.subtype = B.comap N.subtype := by rw [inf_eq_left.2 inf_le_right]
  refine ⟨e', hl', hu', hnb', hsame', (isHeckeNbr_iff P i e' M).2 ⟨hG2, hG1, ⟨?_⟩⟩⟩
  exact χ3.symm.trans ((Submodule.quotEquivOfEq _ _ hc2).trans (χ4.trans ((Submodule.quotEquivOfEq _ _ hc3).trans ψ1)))
end Formalism.L2.Col
