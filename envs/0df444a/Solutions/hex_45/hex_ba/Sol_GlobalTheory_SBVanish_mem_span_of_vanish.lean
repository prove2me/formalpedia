-- Prove2me | solution 1 for GlobalTheory.SBVanish.mem_span_of_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:31.9369+00:00
-- url     : https://prove2.me/submissions/69424c11-bc0c-4e84-ac82-39425358c470

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSupportVanishingIdeal
import Theorems.hex_58.hex_bf.Thm_GlobalTheory_SBVanish_mem_of_sep
import Theorems.hex_9d.hex_eb.Thm_GlobalTheory_IrredSB_cover
import Theorems.hex_2a.hex_51.Thm_GlobalTheory_IrredSB_exists_sep
import Theorems.hex_46.hex_c7.Thm_GlobalTheory_IrredSB_modul_mem_SB
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_IrredSB_pair_add_right
import Theorems.hex_41.hex_11.Thm_GlobalTheory_IrredSB_pair_single
import Theorems.hex_1a.hex_0d.Thm_GlobalTheory_SBUnif_sb_lattice_bounds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory GlobalTheory.SBVanish
namespace GlobalTheory.SBVanish
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (ψ0 : AddChar k ℂ), Continuous ψ0 →
    (∀ x : k, ‖ψ0 x‖ = 1) → ψ0 ≠ 1 → ∀ (I : Set (Y × Y')) (φ : Matrix Y Y' k → ℂ), φ ∈ GlobalTheory.WeilM.SB (Matrix Y Y' k) →
    (∀ t : Matrix Y Y' k, (∀ r q, (r, q) ∈ I → t r q = 0) → φ t = 0) →
    φ ∈ Submodule.span ℂ {f | ∃ z : Matrix Y Y' k, (∀ r q, (r, q) ∉ I → z r q = 0) ∧
      ∃ φ' ∈ GlobalTheory.WeilM.SB (Matrix Y Y' k), f = (fun t => ψ0 (∑ r, ∑ q, t r q * z r q) * φ' t) - φ'} := by
  intro k _ _ _ _ _ Y Y' _ _ _ _ ψ0 hc hn1 hne I φ hφ hv
  classical
  let ψk : AddChar k Circle :=
    { toFun := fun x => ⟨ψ0 x, mem_sphere_zero_iff_norm.2 (hn1 x)⟩
      map_zero_eq_one' := Circle.ext (by simp)
      map_add_eq_mul' := fun x y => Circle.ext (ψ0.map_add_eq_mul x y) }
  have hψk : ∀ x, (ψk x : ℂ) = ψ0 x := fun _ => rfl
  have hck : Continuous ψk := hc.subtype_mk _
  have hk1 : ψk ≠ 1 := fun h => hne (by
    ext x
    rw [← hψk, h]
    simp)
  obtain ⟨n, hn, hinv, hsupp⟩ := GlobalTheory.SBUnif.sb_lattice_bounds k Y Y' φ hφ
  obtain ⟨P, hP⟩ := GlobalTheory.IrredSB.cover (k := k) (Y := Y) (Y' := Y') hn hn
  have hn' : (n : k) ≠ 0 := by exact_mod_cast hn.ne'
  refine mem_of_sep (fun b t => (ψk (GlobalTheory.IrredSB.pair b t) : ℂ)) {z | ∀ r q, (r, q) ∉ I → z r q = 0}
    (fun b t u => by rw [GlobalTheory.IrredSB.pair_add_right, AddChar.map_add_eq_mul, Circle.coe_mul])
    (GlobalTheory.WeilM.SB (Matrix Y Y' k)) _ (fun f hf b => GlobalTheory.IrredSB.modul_mem_SB ψk hck hf b)
    ?_ (GlobalTheory.IrredSB.lat k Y Y' n)
    (P.filter fun p => φ p ≠ 0) ?_ φ hφ ?_
  · intro f hf b hb
    refine Submodule.subset_span ⟨b, hb, f, hf, ?_⟩
    simp only [hψk, GlobalTheory.IrredSB.pair, mul_comm (b _ _)]
  · intro p hp
    have hp0 : φ p ≠ 0 := (Finset.mem_filter.1 hp).2
    have : ¬ ∀ r q, (r, q) ∈ I → (n : k)⁻¹ * p r q ∈ 𝒪[k] := fun h => hp0 (by
      let u : Matrix Y Y' k := fun r q => if (r, q) ∈ I then -((n : k)⁻¹ * p r q) else 0
      have hu : ∀ r q, u r q ∈ 𝒪[k] := fun r q => by
        by_cases hI : (r, q) ∈ I
        · simp only [u, if_pos hI]
          exact neg_mem (h r q hI)
        · simp only [u, if_neg hI]
          exact zero_mem _
      rw [← hinv u hu p]
      refine hv _ fun r q hI => ?_
      show p r q + n • u r q = 0
      simp only [u, if_pos hI, nsmul_eq_mul]
      field_simp
      ring)
    push Not at this
    obtain ⟨r, q, hI, hrq⟩ := this
    obtain ⟨b, hb, hb'⟩ := GlobalTheory.IrredSB.exists_sep ψk hck hk1 hrq
    refine ⟨Matrix.single r q (b * (n : k)⁻¹), fun r' q' h' => ?_, ?_, ?_⟩
    · refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
      rintro ⟨rfl, rfl⟩
      exact h' hI
    · rintro _ ⟨u, hu, rfl⟩
      rw [GlobalTheory.IrredSB.pair_single]
      have : b * (n : k)⁻¹ * (nsmulAddMonoidHom n u : Matrix Y Y' k) r q = b * u r q := by
        show b * (n : k)⁻¹ * (n • u r q) = b * u r q
        rw [nsmul_eq_mul]
        field_simp
      rw [this, hb _ (hu r q)]
      rfl
    · rw [GlobalTheory.IrredSB.pair_single, mul_assoc]
      exact fun h => hb' (Circle.ext h)
  · intro t ht
    obtain ⟨p, hp, _, ⟨u, hu, rfl⟩, rfl⟩ := hP t (hsupp t ht)
    refine ⟨p, Finset.mem_filter.2 ⟨hp, ?_⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    rw [← hinv u hu p]
    exact ht
end GlobalTheory.SBVanish
