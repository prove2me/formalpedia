-- Prove2me | solution 1 for GlobalTheory.SW.TensVac.Good.vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:35:49.49504+00:00
-- url     : https://prove2.me/submissions/c03068d9-2658-4bd5-9c58-ffb92217c80f

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_99.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExOfPow
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndexStatement
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Theorems.hex_6e.hex_bd.Thm_GlobalTheory_SW_TensVac_crdHom_bijective
import Theorems.hex_67.hex_43.Thm_GlobalTheory_SW_TensVac_om_crdHom
import Theorems.hex_9d.hex_2c.Thm_GlobalTheory_SW_TensVac_Good_eps_two
import Theorems.hex_07.hex_25.Thm_GlobalTheory_SW_Vac_fg_map
import Theorems.hex_be.hex_c9.Thm_GlobalTheory_SW_Vac_vacuum
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TensVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}
variable {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
namespace GlobalTheory.SW.TensVac
namespace Good
theorem _root_.solution (hs : IsSympl X bas) (hA : Good X w A) : ∃ v : TF n g, IsVac X bas w A v ∧
    ∀ v', IsSB v' → (∀ y ∈ A, epsW X w y • heisG X bas y v' = v') → ∃ c : ℂ, v' = c • v := by
  set e := AddEquiv.ofBijective (crdHom (n := n) hs) (crdHom_bijective hs) with he
  have hee : ∀ y, e.symm (crdHom hs y) = y := fun y => e.symm_apply_apply y
  have hce : ∀ p, crdHom hs (e.symm p) = p := fun p => e.apply_symm_apply p
  have hmem : ∀ y, crdHom hs y ∈ A.map (crdHom hs) ↔ y ∈ A := fun y =>
    AddSubgroup.mem_map_iff_mem (crdHom_bijective hs).1
  have hsd : ∀ p, p ∈ A.map (crdHom hs) ↔ ∀ p' ∈ A.map (crdHom hs),
      ∃ m : ℤ, (∑ k, (p.1 k ⬝ᵥ p'.2 k - p'.1 k ⬝ᵥ p.2 k) : ℚ) = m := by
    intro p
    constructor
    · intro hp p' hp'
      obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hp
      obtain ⟨y', hy', rfl⟩ := AddSubgroup.mem_map.1 hp'
      obtain ⟨m, hm⟩ := (hA.2.1 y).1 hy y' hy'
      exact ⟨-m, by rw [om_crdHom hs, hm]; push_cast; ring⟩
    · intro H
      rw [← hce p]
      refine AddSubgroup.mem_map_of_mem _ ((hA.2.1 _).2 fun y' hy' => ?_)
      obtain ⟨m, hm⟩ := H _ (AddSubgroup.mem_map_of_mem _ hy')
      refine ⟨-m, ?_⟩
      rw [← hce p, om_crdHom hs] at hm
      push_cast; linarith
  have hnorm : ∀ p ∈ A.map (crdHom hs), ‖epsW X w (e.symm p)‖ = 1 := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hp
    rw [hee]
    have h2 := congrArg norm (hA.2.2 y hy).1
    rw [norm_pow, norm_one] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have hsemi : ∀ p ∈ A.map (crdHom hs), ∀ p' ∈ A.map (crdHom hs),
      epsW X w (e.symm (p + p')) = epsW X w (e.symm p) * epsW X w (e.symm p') *
        cexp (π * I * ((∑ k, (p.1 k ⬝ᵥ p'.2 k - p'.1 k ⬝ᵥ p.2 k) : ℚ) : ℂ)) := by
    intro p hp p' hp'
    obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hp
    obtain ⟨y', hy', rfl⟩ := AddSubgroup.mem_map.1 hp'
    rw [← map_add, hee, hee, hee, (hA.2.2 y hy).2 y' hy', om_crdHom hs]
    congr 2
    push_cast; ring
  have hord : ∃ m : ℕ, 0 < m ∧ ∀ p ∈ A.map (crdHom hs), epsW X w (e.symm (m • p)) = 1 := by
    refine ⟨2, two_pos, fun p hp => ?_⟩
    obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hp
    rw [← map_nsmul, hee]
    exact Good.eps_two hs hA hy
  obtain ⟨v, hv1, hv2, hv3, hv4⟩ := Vac.vacuum (Fin n) (Fin g) (A.map (crdHom hs))
    (fun p => epsW X w (e.symm p)) (Vac.fg_map hA.1 _) hsd hnorm hsemi hord
  refine ⟨v, ⟨hv1, hv2, fun y hy => ?_⟩, fun v' hv' hfix => hv4 v' hv' fun p hp => ?_⟩
  · have := hv3 _ ((hmem y).2 hy)
    rwa [hee] at this
  · obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hp
    rw [hee]; exact hfix y hy
end Good
end GlobalTheory.SW.TensVac
