-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Mv.MovesComposeU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:19:41.901859+00:00
-- url     : https://prove2.me/submissions/5196100c-2224-4cd8-83ee-7642887dfab4

import Definitions.hex_6e.hex_5d.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_GenModelXiOf
import Definitions.hex_6a.hex_f6.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_FourierTransformIdentityHolds
import Definitions.hex_e1.hex_8c.Def_Formalism_LocalToGlobal_PairingIndexBounds_ModelLatticeMoves_ModelIndexPairings_RelIndexLeOfPairing
import Theorems.hex_ca.hex_2c.Thm_Formalism_L2_PairingIndexBounds_Mv_ratio_cocycle
import Theorems.hex_7a.hex_25.Thm_Formalism_L2_PairingIndexBounds_Mv_pos_div_ne
import Theorems.hex_6e.hex_82.Thm_Formalism_L2_PairingIndexBounds_Mv_fixed_of_good
import Theorems.hex_ab.hex_69.Thm_Formalism_L2_PairingIndexBounds_Mv_heisenberg_unitary_holds
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_c8.hex_ce.Thm_Formalism_L2_Th1_H_interFixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Th1.H
namespace Formalism.L2.PairingIndexBounds.Mv
theorem _root_.solution (hMU : MovesU) (hXE : XiExists) (hXI : XiInter) : MovesComposeU := by
  intro V _ _ H α A B Λ₀ Λ₁ Λ₂ hH hA hB g0 g1 g2 h01 h12 h02 θ hθ
  classical
  obtain ⟨hbc, hheis⟩ := heisenberg_unitary_holds V H α A B hH hA hB
  obtain ⟨hfa, hfb⟩ := fixed_of_good H α A B Λ₀ g0 θ hθ
  obtain ⟨Xi, hXi, -⟩ := hXE ℂ A B (V → ℂ) (cU H A B) (wA H α A) (wB H α B) hbc hheis
    (Λ₀.addSubgroupOf A) θ hfa hfb
  obtain ⟨Xi', hXi'⟩ := LinearMap.exists_extend Xi
  have hext : ∀ (Φ : A → ℂ) (h : Φ ∈ Sch (cU H A B) (Λ₀.addSubgroupOf A)), Xi' Φ = Xi ⟨Φ, h⟩ := by
    intro Φ h
    rw [← hXi']; rfl
  obtain ⟨m1, pos01, eq01⟩ := hMU V H α A B Λ₀ Λ₁ hH hA hB g0 g1 h01 θ hθ Xi hXi
  obtain ⟨m2, pos02, eq02⟩ := hMU V H α A B Λ₀ Λ₂ hH hA hB g0 g2 h02 θ hθ Xi hXi
  have hθ1 : inter H α Λ₀ Λ₁ θ ∈ fixedBy H α Λ₁ := interFixed V H hH Λ₀ Λ₁ α g1.1 h01 θ hθ
  let Xi1 : Sch (cU H A B) (Λ₁.addSubgroupOf A) →ₗ[ℂ] (V → ℂ) :=
    (((Real.sqrt (volA A Λ₀ Λ₁))⁻¹ : ℝ) : ℂ) • (Xi' ∘ₗ (Sch (cU H A B) (Λ₁.addSubgroupOf A)).subtype)
  have hXi1 : IsXi (cU H A B) (wA H α A) (wB H α B) (Λ₁.addSubgroupOf A) (inter H α Λ₀ Λ₁ θ) Xi1 := by
    intro a b
    obtain ⟨mb, eb⟩ := (hXI ℂ A B (V → ℂ) (cU H A B) (wA H α A) (wB H α B) hbc hheis
      (Λ₀.addSubgroupOf A) θ Xi hXi _ m1).2 b
    obtain ⟨ma, ea⟩ := (hXI ℂ A B (V → ℂ) (cU H A B) (wA H α A) (wB H α B) hbc hheis
      (Λ₀.addSubgroupOf A) θ Xi hXi _ mb).1 a
    change (((Real.sqrt (volA A Λ₀ Λ₁))⁻¹ : ℝ) : ℂ) • Xi' (gen (cU H A B) (Λ₁.addSubgroupOf A) a b) = _
    rw [eq01, map_smul, map_smul, ← eb, ← ea]
    congr 1
    exact hext _ ma
  obtain ⟨m12, pos12, eq12⟩ := hMU V H α A B Λ₁ Λ₂ hH hA hB g1 g2 h12 _ hθ1 Xi1 hXi1
  rw [eq12, eq02, ← hext _ m2]
  change _ • ((((Real.sqrt (volA A Λ₀ Λ₁))⁻¹ : ℝ) : ℂ) • Xi' (ind ((Λ₂.addSubgroupOf A : AddSubgroup A) : Set A))) = _
  rw [smul_smul, ← Complex.ofReal_mul]
  congr 2
  have hc : volA A Λ₀ Λ₁ * volA A Λ₁ Λ₂ = volA A Λ₀ Λ₂ := by
    unfold volA at pos01 pos12 ⊢
    obtain ⟨n1, n2⟩ := pos_div_ne pos01
    obtain ⟨-, n4⟩ := pos_div_ne pos12
    exact ratio_cocycle (Λ₀ ⊓ A) (Λ₁ ⊓ A) (Λ₂ ⊓ A) n1 n2 n4
  rw [← hc, Real.sqrt_mul pos01.le, mul_inv, mul_comm]
end Formalism.L2.PairingIndexBounds.Mv
