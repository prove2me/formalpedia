-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeTransfer.stTransfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:17:52.032387+00:00
-- url     : https://prove2.me/submissions/1bba1281-561d-4ff6-b3d7-ac585ed21840

import Mathlib
import Definitions.hex_3c.hex_f3.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_InhabitedFinite
import Definitions.hex_26.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeOperatorsSpanAndFaithfulStatement
import Definitions.hex_cf.hex_db.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TransferStatementBis
import Theorems.hex_3f.hex_23.Thm_GlobalTheory_CompanionTheory_HeckeTransfer_word_mul_idem
import Theorems.hex_78.hex_7f.Thm_GlobalTheory_CompanionTheory_HeckeTransfer_sum_reverse_eq_zero
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_CompanionTheory_HeckeTransfer_avg_sigma
import Theorems.hex_3c.hex_f0.Thm_GlobalTheory_CompanionTheory_HeckeTransfer_word_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_73.hex_59.Thm_GlobalTheory_T_hecke_operators_span_and_faithful
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil



set_option autoImplicit false
open CompanionTheory.Rg.Fl
open CompanionTheory.D.gk.admitted (stdPoly word word_nil word_cons)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeTransfer
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Subgroup G} {σ : G →* (H →L[ℂ] H)} {v : H}
namespace GlobalTheory.CompanionTheory.HeckeTransfer
theorem _root_.solution : StTransfer := by
  intro G _ K M hK hPI H _ _ _ σ _ E hA g
  obtain ⟨T, hT, -, -⟩ := GlobalTheory.T.hecke_operators_span_and_faithful G K hK
  have hfin : ∀ x : G, (MulAction.orbit K (x : G ⧸ K)).Finite := hK
  let S : G → Finset (G ⧸ K) := fun x => (hfin x).toFinset
  have hS : ∀ x, (↑(S x) : Set (G ⧸ K)) = MulAction.orbit K (x : G ⧸ K) :=
    fun x => (hfin x).coe_toFinset
  let b : G → Hk K := fun x => (((S x).card : ℂ)⁻¹ • T x : Hk K)
  have hb : ∀ u : H, (∀ k ∈ K, σ k u = u) → ∀ x, E (σ x u) =
      phi K σ u ((b x : Module.End ℂ ((G ⧸ K) →₀ ℂ)) (dlt K)) :=
    fun u hu x => avg_sigma hA hu x (T x) (S x) (hS x) (hT x (S x) (hS x))
  have hEE : E * E = E := by
    ext v
    exact hA.2.1 (E v) (hA.1 v)
  have hpoly : stdPoly E (fun i => σ (g i)) * E = stdPoly E (fun i => σ (g i)) := by
    unfold CompanionTheory.D.gk.admitted.stdPoly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [mul_assoc, word_mul_idem hEE]
  have key : ∀ u : H, (∀ k ∈ K, σ k u = u) → (stdPoly E fun i => σ (g i)) u = 0 := by
    intro u hu
    let A : (H →L[ℂ] H) →+ H :=
      { toFun := fun W => W u, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let L : Hk K →+ H :=
      { toFun := fun h => phi K σ u ((h : Module.End ℂ ((G ⧸ K) →₀ ℂ)) (dlt K)),
        map_zero' := by simp,
        map_add' := fun x y => by simp [map_add] }
    have hw : ∀ π : Equiv.Perm (Fin M), A (word E (List.ofFn fun i => σ (g (π i)))) =
        L (List.ofFn fun i => b (g (π i))).reverse.prod := by
      intro π
      have := word_apply hA b hb hu (List.ofFn fun i => g (π i))
      rw [List.map_ofFn, List.map_ofFn] at this
      exact this
    have h0 := sum_reverse_eq_zero (fun i => b (g i)) (hPI _)
    show A (stdPoly E fun i => σ (g i)) = 0
    unfold CompanionTheory.D.gk.admitted.stdPoly
    rw [map_sum]
    calc ∑ π : Equiv.Perm (Fin M), A (↑↑(Equiv.Perm.sign π) * word E (List.ofFn fun i => σ (g (π i))))
        = ∑ π : Equiv.Perm (Fin M), (Equiv.Perm.sign π : ℤ) • L (List.ofFn fun i => b (g (π i))).reverse.prod := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [← zsmul_eq_mul, map_zsmul, hw]
      _ = L (∑ π : Equiv.Perm (Fin M), (Equiv.Perm.sign π : ℤ) • (List.ofFn fun i => b (g (π i))).reverse.prod) := by
          rw [map_sum]
          simp only [map_zsmul]
      _ = 0 := by rw [h0, map_zero]
  ext v
  rw [ContinuousLinearMap.zero_apply, ← hpoly, ContinuousLinearMap.mul_apply]
  exact key _ (hA.1 v)
end GlobalTheory.CompanionTheory.HeckeTransfer
