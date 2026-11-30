-- Prove2me | solution 1 for GlobalTheory.DegCnt.DualPos.near_of_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:53:57.720144+00:00
-- url     : https://prove2.me/submissions/e18383e8-f7a6-4930-b01b-b87548ac2e2e

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModulesStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairSplitTermNearReferenceBySkew
import Theorems.hex_45.hex_30.Thm_GlobalTheory_DegCnt_DualPos_bd_add
import Theorems.hex_0e.hex_8e.Thm_GlobalTheory_DegCnt_DualPos_bd_mono
import Theorems.hex_ef.hex_06.Thm_GlobalTheory_DegCnt_DualPos_smul_le_iff
import Theorems.hex_32.hex_2d.Thm_GlobalTheory_DegCnt_DualPos_star_one_mem
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_DegCnt_DualPos_B_smul
import Theorems.hex_ef.hex_19.Thm_GlobalTheory_DegCnt_DualPos_core
import Theorems.hex_ed.hex_4c.Thm_GlobalTheory_DegCnt_DualPos_exists_lift
import Theorems.hex_c3.hex_81.Thm_GlobalTheory_DegCnt_DualPos_lift_bd
import Theorems.hex_2a.hex_9c.Thm_GlobalTheory_DegCnt_DualPos_e_mem_X
import Theorems.hex_66.hex_58.Thm_GlobalTheory_DegCnt_DualPos_e_mem_II
import Theorems.hex_3c.hex_f8.Thm_GlobalTheory_DegCnt_DualPos_dualPart_fg
import Theorems.hex_87.hex_5e.Thm_GlobalTheory_DegCnt_DualPos_hermFramePair_lattice_decomposes_dualSpanPart
import Theorems.hex_65.hex_b0.Thm_GlobalTheory_DegCnt_DualPos_dualPart_le
import Theorems.hex_fb.hex_d0.Thm_GlobalTheory_DegCnt_DualPos_span_hermFramePair_lattice_eq_sup
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_da.hex_ce.Thm_GlobalTheory_DegCnt_Monomial_B_smul
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_DegCnt_NFGeom_e_mem_II
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_T_hermFramePairNormalForm_geometry_summary
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_T_hermFramePair_ideal_kills_discriminantModules
import Theorems.hex_0f.hex_46.Thm_GlobalTheory_UnimodQuot_star_mem_one
import Theorems.hex_fe.hex_70.Thm_GlobalTheory_exists_integer_add_star_eq_one_of_isCMUnram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DualPos
namespace GlobalTheory.DegCnt.DualPos
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → ∀ 𝔠 : Ideal (𝓞 K), 𝔠 ≠ ⊥ → (∀ x ∈ 𝔠, ∃ y ∈ 𝔠, (y : K) = star (x : K)) → (∀ x ∈ 𝔠, (N.T : 𝓞 K) ∣ x) → (∀ (l : ℕ) (hl : l ≤ r + 1), l ≤ N.j → Dl N.F N.F' l hl ≠ 0 → ∀ x ∈ 𝔠, ∀ y ∈ ipow N.𝔡 (2 * ∑ a ∈ Finset.range l, ((r : ℤ) - a)), (x : K) * y / Dl N.F N.F' l hl ∈ (1 : Submodule (𝓞 K) K) ∧ (x : K) * y / star (Dl N.F N.F' l hl) ∈ (1 : Submodule (𝓞 K) K)) → N.Split Λ → ∀ e : ℕ, 2 ≤ e → 𝔠 ^ e • (N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F')) ≤ Λ → 𝔠 ^ e • (Λ ⊓ rs (𝓞 K) (N.F.Xa N.j)) ≤ N.P0 → 𝔠 ^ e • (Λ ⊓ rs (𝓞 K) (N.F'.Xa N.j)) ≤ N.P0 → Λ ⊓ rs (𝓞 K) (II N.F N.F') ≤ N.P0 → ∃ s ∈ N.ZI, N.Near (𝔠 ^ (6 * e + 30)) (s • Λ) := by
  intro K V _ _ _ _ _ _ _ _ H hK r N g Λ hg hT c hc0 hcs hcT hcD hsp n _ h1 _ _ h4
  obtain ⟨hNF, hL, hC, -, -, -, -, -, -, -, -, hPi⟩ := GlobalTheory.T.hermFramePairNormalForm_geometry_summary K V H hK r N
  obtain ⟨k1, k2, k3⟩ := GlobalTheory.T.hermFramePair_ideal_kills_discriminantModules K V H hK r N g Λ hg hT c hc0 hcs hcT hcD
  obtain ⟨t, ht⟩ := GlobalTheory.exists_integer_add_star_eq_one_of_isCMUnram K hK
  have hU : IsUnimod H Λ := hT.1.1
  let J := {b : Fin r // N.j ≤ b.val}
  let e : J → V := fun b => N.F.e b.1.castSucc
  let f : J → V := fun b => N.ist b.1
  have hef : ∀ a b, H.B (e a) (f b) = if a = b then 1 else 0 := fun a b => by
    simp only [e, f, N.ist_e a.1 b.1 b.2]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  have heI : Submodule.span K (Set.range e) ≤ II N.F N.F' := by
    rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact e_mem_II N b.1 b.2
  have hII : II N.F N.F' ≤ V0 N.F N.F' := inf_le_left.trans (le_sup_left.trans le_sup_left)
  have hV0 : ∀ x ∈ V0 N.F N.F', ∀ b, H.B x (e b) = 0 := fun x hx b =>
    (hNF.2.2.2.2.2.1 _ (e_mem_X _ b.1)).2 (e_mem_II N b.1 b.2) x hx
  have hWt : ∀ x ∈ N.Wt, ∀ b, H.B x (e b) = 0 := fun x hx b => by
    rw [← H.herm, hL.1 x hx _ (hII (e_mem_II N b.1 b.2)), star_zero]
  have hMf : ∀ y ∈ dualPart N, y ∈ Submodule.span K (Set.range f) := fun y hy => by
    have h : N.Ist ≤ Submodule.span K (Set.range f) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨b, hb, rfl⟩; exact ⟨⟨b, hb⟩, rfl⟩
    exact h (dualPart_le N hy)
  have hMP : dualPart N ≤ N.P0 := le_sup_right
  have hst : StarSt K (⊤ : Ideal (𝓞 K)) := fun x _ => by
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 (GlobalTheory.UnimodQuot.star_mem_one (Submodule.mem_one.2 ⟨x, rfl⟩))
    exact ⟨y, trivial, hy⟩
  have hint : ∀ x ∈ Λ, ∀ y ∈ Λ, H.B x y ∈ (1 : Submodule (𝓞 K) K) := fun x hx => by
    rw [← hU.2] at hx
    exact ((mem_dual_iff H Λ x).1 hx).2
  obtain ⟨Ψ, hΨ⟩ := exists_lift H hU hef (c • dualPart N) ((dualPart_fg N).of_le Submodule.smul_le_right)
    (fun y hy => hMf y (Submodule.smul_le_right hy)) (fun y hy x hx => by
      rw [← H.herm]
      exact star_one_mem hst (((mem_dual_iff H _ y).1 (k3 (Submodule.smul_mono le_rfl hMP hy))).2 x
        (h4 ⟨hx.1, heI hx.2⟩)))
  let π := N.Pi.projection N.Wt hC.symm
  have hlin : ∀ (L : V →ₗ[K] V) (a : 𝓞 K) v, L (a • v) = a • L v := fun L a v => by
    rw [← algebraMap_smul K a v, map_smul, algebraMap_smul]
  obtain ⟨s, hs1, hs2, hs3, hs4, hs5⟩ := core H e f hef (fun a b => N.F.iso _ _)
    (fun a b => N.ist_iso _ _ a.2 b.2) N.P0 (N.P0 ⊓ rs (𝓞 K) (V0 N.F N.F')) (dualPart N) Λ N.Pi
    (by rw [hPi, span_hermFramePair_lattice_eq_sup]) c hst hcs n t ht inf_le_left hMP (hermFramePair_lattice_decomposes_dualSpanPart N) (fun x hx => hV0 x hx.2) hMf
    (fun b => by rw [hPi]; exact Submodule.mem_sup_left (hII (e_mem_II N b.1 b.2))) (smul_le_iff.1 h1) hint k2 k3
    (π ∘ₗ Ψ) (fun y _ => Submodule.projection_apply_mem hC.symm _) (fun y hy b => by
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc0
      have h := (hΨ _ (Submodule.smul_mem_smul ha hy)).2 b
      rw [hlin, ← smul_sub, B_smul, Algebra.smul_def, mul_eq_zero] at h
      have h' := h.resolve_left (by simpa using ha0)
      have h2 := hWt _ (Submodule.sub_projection_mem hC.symm (Ψ y)) b
      have e1 : (π ∘ₗ Ψ) y - y = (Ψ y - y) - (Ψ y - π (Ψ y)) := by
        rw [LinearMap.comp_apply]; abel
      rw [e1, map_sub, LinearMap.sub_apply, h', h2, sub_self])
    (fun y hy => by
      refine bd_add (n := 1) (m := 3) fun a ha => ?_
      rw [pow_one] at ha
      rw [← hlin]
      exact lift_bd N hU hL hsp k1 (hΨ _ (Submodule.smul_mem_smul ha hy)).1
        (Submodule.projection_apply_mem hC.symm _) (Submodule.sub_projection_mem hC.symm _))
  have hsI : ∀ v, s v - v ∈ II N.F N.F' := fun v => by
    rw [← neg_sub]; exact Submodule.neg_mem _ (heI (hs2 v))
  refine ⟨s, ⟨⟨Subgroup.subset_closure ⟨⟨hs1, s.bijective, fun a => ?_, fun y _ => (hsI y).1⟩,
    ⟨hs1, s.bijective, fun a => ?_, fun y _ => (hsI y).2⟩⟩, ?_⟩, ?_⟩, ?_, ?_⟩
  · have := hs3 _ (hV0 _ (Submodule.mem_sup_left (Submodule.mem_sup_left (e_mem_X N.F a))))
    simp [this]
  · have := hs3 _ (hV0 _ (Submodule.mem_sup_left (Submodule.mem_sup_right (e_mem_X N.F' a))))
    simp [this]
  · exact (mem_fixingSubgroup_iff _).2 fun y hy => hs3 y (hV0 y hy)
  · exact (mem_fixingSubgroup_iff _).2 fun y hy => hs3 y (hWt y hy)
  · refine le_inf (smul_le_iff.2 fun x hx => bd_mono (hs4 x hx) (by omega)) (Submodule.smul_le_right.trans ?_)
    intro x hx
    show x ∈ N.Pi
    rw [hPi, ← span_hermFramePair_lattice_eq_sup]
    exact Submodule.subset_span hx
  · exact smul_le_iff.2 fun x hx => bd_mono (hs5 x hx.1 hx.2) (by omega)
end GlobalTheory.DegCnt.DualPos
