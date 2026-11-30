-- Prove2me | solution 1 for GlobalTheory.DegCnt.InnerIndex.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:53:58.827657+00:00
-- url     : https://prove2.me/submissions/fbd62fe0-d20f-444b-9b4e-24c18272bd06

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_09.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeQuotientGensAndIntermediateCount
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxSupRight
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModules
import Definitions.hex_a6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairInnerLatticeIndicesAndGenerators
import Theorems.hex_46.hex_ba.Thm_GlobalTheory_DegCnt_InnerIndex_idx_le_of_rel
import Theorems.hex_09.hex_ca.Thm_P2M_GlobalTheory_DegCnt_InnerIndex_gidx_of_le__68728b2cdd38
import Theorems.hex_04.hex_4e.Thm_GlobalTheory_DegCnt_InnerIndex_latMod_inf
import Theorems.hex_9b.hex_0f.Thm_GlobalTheory_DegCnt_InnerIndex_latMod_sup
import Theorems.hex_da.hex_9b.Thm_GlobalTheory_DegCnt_InnerIndex_gens_of_torsion
import Theorems.hex_ea.hex_ef.Thm_GlobalTheory_DegCnt_InnerIndex_perp_anti
import Theorems.hex_c0.hex_b8.Thm_GlobalTheory_DegCnt_InnerIndex_rad_sup
import Theorems.hex_6d.hex_e3.Thm_GlobalTheory_DegCnt_InnerIndex_rad_perp
import Theorems.hex_d8.hex_ec.Thm_GlobalTheory_DegCnt_InnerIndex_quot_inf
import Theorems.hex_58.hex_e5.Thm_GlobalTheory_DegCnt_InnerIndex_idx_eq_del
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8d.hex_d1.Thm_GlobalTheory_DegCnt_Compl_gen_glue
import Theorems.hex_5e.hex_6a.Thm_GlobalTheory_DegCnt_Compl_main
import Theorems.hex_1e.hex_15.Thm_GlobalTheory_DegCnt_DelScale_le_of_latMod
import Theorems.hex_8a.hex_20.Thm_GlobalTheory_DegCnt_DelScale_main
import Theorems.hex_31.hex_e4.Thm_GlobalTheory_DegCnt_Kill_main
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_ff.hex_cc.Thm_GlobalTheory_Mass_LatticeGens_idxN_smul_mem
import Theorems.hex_ed.hex_b6.Thm_GlobalTheory_UnimodQuot_isUnimodMod_quot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.InnerIndex
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
open GlobalTheory.UnimodQuot GlobalTheory.DegCnt.Kill
variable (H : HermSpace K V) {X X' : Submodule K V} {Λ : Submodule (𝓞 K) V}
  (hX : ∀ x ∈ X, ∀ y ∈ X, H.B x y = 0) (hX' : ∀ x ∈ X', ∀ y ∈ X', H.B x y = 0)
  (hr : ∀ x ∈ X, (∀ y ∈ X', H.B x y = 0) → x ∈ X') (hr' : ∀ x ∈ X', (∀ y ∈ X, H.B x y = 0) → x ∈ X)
include hX hX' hr hr'
namespace GlobalTheory.DegCnt.InnerIndex
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hU : IsUnimod H Λ) {Y : Submodule K V} (hY : X = Y ⊔ X ⊓ X')
    {M L L' Λ₁ A A' : Submodule (𝓞 K) V}
    (eM : M = (Λ ⊓ rs (𝓞 K) (perp H (X ⊓ X'))) ⊔ rs (𝓞 K) (X ⊓ X'))
    (eL : L = rs (𝓞 K) (perp H (X ⊔ X')) ⊓ (Λ ⊔ rs (𝓞 K) X))
    (eL' : L' = rs (𝓞 K) (perp H (X ⊔ X')) ⊓ (Λ ⊔ rs (𝓞 K) X'))
    (e1 : Λ₁ = M ⊓ rs (𝓞 K) (perp H (X ⊔ X')))
    (eA : A = (Λ ⊓ rs (𝓞 K) X) ⊔ rs (𝓞 K) (X ⊓ X')) (eA' : A' = (Λ ⊓ rs (𝓞 K) X') ⊔ rs (𝓞 K) (X ⊓ X')) :
    (idx L Λ₁ : ℝ) * idx (M ⊓ rs (𝓞 K) (X ⊔ X')) (A ⊔ A') = del H (A ⊔ A') ∧ idx L' Λ₁ = idx L Λ₁ ∧
      Λ₁ ≤ L ⊓ L' ∧ idx (L ⊓ L') Λ₁ ≤ idx (M ⊓ rs (𝓞 K) (X ⊔ X')) (A ⊔ A') ∧
      GenBy L Λ₁ (Module.finrank K Y) := by
  obtain ⟨a1, a2, a3⟩ := idx_eq_del H hX hX' hr hr' hK hU rfl rfl eM
  obtain ⟨b1, b2, b3⟩ := idx_eq_del H hX' hX hr' hr hK hU (sup_comm X X') (inf_comm X X') eM
  rw [a1] at eL
  rw [b1] at eL'
  rw [← eL, ← e1] at a2 a3
  rw [← eL', ← e1] at b2 b3
  have hXI : ∀ x ∈ X, ∀ y ∈ X ⊓ X', H.B x y = 0 := fun x hx y hy => hX x hx y hy.1
  have hXI' : ∀ x ∈ X', ∀ y ∈ X ⊓ X', H.B x y = 0 := fun x hx y hy => hX' x hx y hy.2
  rw [← quot_inf H inf_le_left hXI, ← eM] at eA
  rw [← quot_inf H inf_le_right hXI', ← eM] at eA'
  have hM := isUnimodMod_quot H hU (I := X ⊓ X') fun x hx y hy => hX x hx.1 y hy.1
  rw [← eM] at hM
  have hIM := (DelScale.le_of_latMod hM.1).1
  have hIU : X ⊓ X' ≤ X ⊔ X' := inf_le_left.trans le_sup_left
  have hrad := rad_sup H hX hX' hr hr'
  have hXP : X ≤ perp H (X ⊓ X') := fun x hx => (mem_perp_iff H _ x).2 (hXI x hx)
  have hXP' : X' ≤ perp H (X ⊓ X') := fun x hx => (mem_perp_iff H _ x).2 (hXI' x hx)
  have hA : IsLatMod A X (X ⊓ X') := eA ▸ latMod_inf hM.1 inf_le_left hXP
  have hA' : IsLatMod A' X' (X ⊓ X') := eA' ▸ latMod_inf hM.1 inf_le_right hXP'
  obtain ⟨-, c2, c3, -⟩ := DelScale.main K V H hK _ _ _ _ hIU hrad
    (latMod_inf hM.1 hIU (sup_le hXP hXP')) (latMod_sup hA hA')
  have hle : A ⊔ A' ≤ M ⊓ rs (𝓞 K) (X ⊔ X') := by
    rw [eA, eA']
    exact sup_le (inf_le_inf_left _ (show rs (𝓞 K) X ≤ rs (𝓞 K) (X ⊔ X') from le_sup_left (a := X)))
      (inf_le_inf_left _ (show rs (𝓞 K) X' ≤ rs (𝓞 K) (X ⊔ X') from le_sup_right (a := X)))
  rw [gidx_of_le' hle] at c2 c3
  have hradI : ∀ x ∈ perp H (X ⊓ X'), (∀ y ∈ perp H (X ⊓ X'), H.B x y = 0) ↔ x ∈ X ⊓ X' :=
    rad_perp H le_rfl fun x hx => ⟨fun _ => hx, fun _ => hXI x hx.1⟩
  have d := (Compl.main K V H hK M _ _ _ hIU (sup_le hXP hXP') hradI hrad hM).1
  rw [inf_eq_right.2 (perp_anti H hIU), ← e1] at d
  refine ⟨by rw [c3, d, a3, mul_comm], by exact_mod_cast b3.trans a3.symm, ?_, ?_, ?_⟩
  · rw [e1, eL, eL']
    exact le_inf (le_inf inf_le_right (inf_le_left.trans le_sup_left))
      (le_inf inf_le_right (inf_le_left.trans le_sup_left))
  · refine idx_le_of_rel (fun y z => ∃ x ∈ X, ∃ x' ∈ X', y - x ∈ M ∧ y - x' ∈ M ∧ z = x - x')
      (by exact_mod_cast c2.ne') ?_ ?_
    · rw [eL, eL']
      rintro y ⟨⟨-, h1⟩, -, h2⟩
      obtain ⟨m, hm, x, hx, e⟩ := Submodule.mem_sup.1 h1
      obtain ⟨m', hm', x', hx', e'⟩ := Submodule.mem_sup.1 h2
      have f : y - x ∈ M := by rw [← e]; simpa using hm
      have f' : y - x' ∈ M := by rw [← e']; simpa using hm'
      refine ⟨x - x', ⟨?_, sub_mem (Submodule.mem_sup_left (S := X) hx) (Submodule.mem_sup_right (T := X') hx')⟩,
        x, hx, x', hx', f, f', rfl⟩
      have := sub_mem f' f
      simpa using this
    · rw [eL, eL', e1, eA, eA']
      rintro y ⟨⟨hy, -⟩, -⟩ w ⟨⟨hw, -⟩, -⟩ _ _ ⟨x, hx, x', hx', f, -, rfl⟩ ⟨u, hu, u', hu', g, -, rfl⟩ h
      obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h
      refine ⟨?_, add_mem (neg_mem hy) hw⟩
      have h1 : u - x - a ∈ X := sub_mem (sub_mem hu hx) ha.2
      have h2 : u - x - a ∈ X' := by
        have : u - x - a = b + (u' - x') := by
          calc u - x - a = (-(x - x') + (u - u')) - a + (u' - x') := by abel
            _ = _ := by rw [← e]; abel
        rw [this]
        exact add_mem hb.2 (sub_mem hu' hx')
      have h3 : -y + w = (w - u) - (y - x) + (u - x - a) + a := by abel
      rw [SetLike.mem_coe, h3]
      exact add_mem (add_mem (sub_mem g f) (hIM ⟨h1, h2⟩)) ha.1
  · obtain ⟨t, h1, h2⟩ := gens_of_torsion (D := rs (𝓞 K) X ⊓ (M ⊔ rs (𝓞 K) (perp H (X ⊔ X'))))
      (Y := Y) (I := X ⊓ X') (A := A) (by rw [← hY]; exact hA)
      (by rw [eA]; exact le_inf inf_le_right (inf_le_left.trans le_sup_left)) a2 (by
        rintro x ⟨hx, hx'⟩
        obtain ⟨m, hm, u, hu, e⟩ := Submodule.mem_sup.1 hx'
        have hL : u ∈ L := by
          rw [eL]
          refine ⟨hu, ?_⟩
          rw [eq_sub_of_add_eq' e]
          exact sub_mem (Submodule.mem_sup_right hx) (Submodule.mem_sup_left hm)
        have h3 := GlobalTheory.Mass.LatticeGens.idxN_smul_mem Λ₁ L hL
        rw [eA]
        refine ⟨?_, Submodule.smul_mem _ _ hx⟩
        rw [← e, smul_add]
        exact add_mem (M.smul_mem _ hm) ((e1.le.trans inf_le_left) h3))
    rw [eA] at h2
    obtain ⟨t', h3, h4⟩ := Compl.gen_glue M _ _ t h2
    exact ⟨t', h3.trans h1, by rw [eL, e1, h4]⟩
end GlobalTheory.DegCnt.InnerIndex
