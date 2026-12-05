-- Prove2me | solution 1 for GlobalTheory.LowerHeckeCount.card_filter_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:32.057049+00:00
-- url     : https://prove2.me/submissions/de462703-4495-4019-b31d-cebdf3cc8717

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_12.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterLowerHeckeRepsEqRelIndexPow
import Theorems.hex_5a.hex_78.Thm_GlobalTheory_LowerHeckeCount_preLat_inv_le
import Theorems.hex_bc.hex_9a.Thm_GlobalTheory_LowerHeckeCount_relIndex_preLat_inv_ne_zero
import Theorems.hex_f8.hex_11.Thm_GlobalTheory_LowerHeckeCount_card_eq_relIndex_of_reps
import Theorems.hex_9c.hex_43.Thm_GlobalTheory_LowerHeckeCount_relIndex_pi_univ
import Theorems.hex_d4.hex_83.Thm_GlobalTheory_LowerHeckeCount_mem_sup_iff_of_mem
import Theorems.hex_8f.hex_88.Thm_GlobalTheory_LowerHeckeCount_sub_mem_iff
import Theorems.hex_9a.hex_84.Thm_GlobalTheory_LowerHeckeCount_cond_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_a2.hex_51.Thm_GlobalTheory_LowerHecke_mem_mLat
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
open Classical
noncomputable section
open GlobalTheory GlobalTheory.LowerHeckeCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {D : Type} [Fintype D] [DecidableEq D]
variable {A : Type} [Fintype A] [DecidableEq A]
namespace GlobalTheory.LowerHeckeCount
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k → ∀ (s : Finset D) (m g y : GL D k), (∃ κ ∈ KO k D, ∃ κ' ∈ KO k D, g = κ * torusElt k D ϖ (indic s) * κ') → (∃ κ'' ∈ KO k D, y = m * g * κ'') → ∀ N : Finset (Matrix D A k), ((∀ ν ∈ N, ∀ i a, valuation k (ν i a) < 1) ∧ ∀ ν : Matrix D A k, (∀ i a, valuation k (ν i a) < 1) → ∃! ν', ν' ∈ N ∧ ∃ μ : Matrix D A k, (∀ i a, valuation k (μ i a) < 1) ∧ ν - ν' = g.1 * μ) → (N.filter fun ν => ∃ ν₁ ν₂ : Matrix D A k, (∀ i a, valuation k (ν₁ i a) < 1) ∧ (∀ i a, valuation k (ν₂ i a) < 1) ∧ m.1 * ν = ν₁ + y.1 * ν₂).card = ((preLat m.1 ⊓ preLat (g⁻¹).1).relIndex (preLat m.1 ⊓ mLat k D)) ^ Fintype.card A ∧ 0 < (preLat m.1 ⊓ preLat (g⁻¹).1).relIndex (preLat m.1 ⊓ mLat k D) := by
  intro k _ _ _ _ A D _ _ _ _ ϖ hϖ s m g y hg hy N hN
  obtain ⟨κ'', hκ'', hyeq⟩ := hy
  have hLgL : preLat (g⁻¹).1 ≤ mLat k D := preLat_inv_le hϖ hg
  let W : AddSubgroup (D → k) := (preLat m.1 ⊓ mLat k D) ⊔ preLat (g⁻¹).1
  have hLgW : preLat (g⁻¹).1 ≤ W := le_sup_right
  have hWL : W ≤ mLat k D := sup_le inf_le_right hLgL
  have hidx : (preLat m.1 ⊓ preLat (g⁻¹).1).relIndex (preLat m.1 ⊓ mLat k D) = (preLat (g⁻¹).1).relIndex W := by
    rw [← AddSubgroup.inf_relIndex_right (preLat m.1 ⊓ preLat (g⁻¹).1), AddSubgroup.relIndex_sup_right,
      ← AddSubgroup.inf_relIndex_right (preLat (g⁻¹).1)]
    congr 1
    ext v
    simp only [AddSubgroup.mem_inf]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h2, h3, h4⟩
    · rintro ⟨h2, h3, h4⟩; exact ⟨⟨h3, h2⟩, h3, h4⟩
  have hpos : 0 < (preLat (g⁻¹).1).relIndex W := by
    have h := AddSubgroup.relIndex_mul_relIndex (preLat (g⁻¹).1) W (mLat k D) hLgW hWL
    have h0 := relIndex_preLat_inv_ne_zero hϖ hg
    rw [← h] at h0
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
  have hcond : ∀ ν : Matrix D A k, (∀ i a, valuation k (ν i a) < 1) →
      ((∃ ν₁ ν₂ : Matrix D A k, (∀ i a, valuation k (ν₁ i a) < 1) ∧ (∀ i a, valuation k (ν₂ i a) < 1) ∧
        m.1 * ν = ν₁ + y.1 * ν₂) ↔ ∀ a, (fun i => ν i a) ∈ W) := by
    intro ν hν
    rw [cond_iff m g y κ'' hκ'' hyeq ν]
    exact forall_congr' fun a => mem_sup_iff_of_mem hLgL (mem_mLat.2 fun i => hν i a)
  let col : Matrix D A k → (A → D → k) := fun ν a i => ν i a
  have hcol : Function.Injective col := fun ν ν' h => by
    funext i a; exact congrFun (congrFun h a) i
  refine ⟨?_, hidx ▸ hpos⟩
  rw [hidx, ← Finset.card_image_of_injective _ hcol]
  refine (card_eq_relIndex_of_reps (AddSubgroup.pi Set.univ fun _ : A => preLat (g⁻¹).1)
    (AddSubgroup.pi Set.univ fun _ : A => W) _ ?_ ?_).trans ?_
  · intro x hx
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_filter] at hν
    rw [AddSubgroup.mem_pi]
    intro a _
    exact (hcond ν (hN.1 ν hν.1)).1 hν.2 a
  · intro x hx
    rw [AddSubgroup.mem_pi] at hx
    let ν : Matrix D A k := fun i a => x a i
    have hνL : ∀ i a, valuation k (ν i a) < 1 := fun i a => mem_mLat.1 (hWL (hx a (Set.mem_univ a))) i
    obtain ⟨ν', ⟨hν'N, μ, hμ, hνμ⟩, huniq⟩ := hN.2 ν hνL
    have hdiff := (sub_mem_iff g ν ν').1 ⟨μ, hμ, hνμ⟩
    refine ⟨col ν', ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_image.2 ⟨ν', Finset.mem_filter.2 ⟨hν'N, (hcond ν' (hN.1 ν' hν'N)).2 fun a => ?_⟩, rfl⟩
      have e : (fun i => ν' i a) = x a - (fun i => (ν - ν') i a) := by
        funext i
        show ν' i a = x a i - (x a i - ν' i a)
        ring
      rw [e]
      exact sub_mem (hx a (Set.mem_univ a)) (hLgW (hdiff a))
    · rw [AddSubgroup.mem_pi]
      intro a _
      exact hdiff a
    · rintro z ⟨hz, hxz⟩
      obtain ⟨ν'', hν'', rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_filter] at hν''
      rw [AddSubgroup.mem_pi] at hxz
      exact congrArg col (huniq ν'' ⟨hν''.1, (sub_mem_iff g ν ν'').2 fun a => hxz a (Set.mem_univ a)⟩)
  · rw [relIndex_pi_univ, Finset.prod_const, Finset.card_univ]
end GlobalTheory.LowerHeckeCount
