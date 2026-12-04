-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.Core.blk_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:16:43.572058+00:00
-- url     : https://prove2.me/submissions/4f470b27-1294-4bf9-88f6-cfd99d6e2254

import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
import Theorems.hex_7b.hex_60.Thm_Formalism_L2_G_RelativeIndexFlags_Core_oddZ
import Theorems.hex_ea.hex_62.Thm_Formalism_L2_G_RelativeIndexFlags_Core_detShift_eq
import Theorems.hex_48.hex_05.Thm_Formalism_L2_G_RelativeIndexFlags_Core_natW_eq
import Theorems.hex_96.hex_4b.Thm_Formalism_L2_G_RelativeIndexFlags_Core_blk_lhs
import Theorems.hex_8c.hex_2b.Thm_Formalism_L2_G_RelativeIndexFlags_Core_even_mat
import Theorems.hex_89.hex_20.Thm_Formalism_L2_G_RelativeIndexFlags_Core_odd_mat
import Theorems.hex_37.hex_3a.Thm_Formalism_GM_GammaExpansion_IsPD_mul
import Theorems.hex_be.hex_78.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_mul
import Theorems.hex_ca.hex_8d.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_mul
import Theorems.hex_18.hex_a4.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_f5.hex_fa.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_mul
import Theorems.hex_fa.hex_51.Thm_Formalism_L2_G_RelativeIndexFlags_Core_gl_map_det
import Theorems.hex_64.hex_29.Thm_Formalism_L2_G_RelativeIndexFlags_Core_lamAt_even
import Theorems.hex_48.hex_e3.Thm_Formalism_L2_G_RelativeIndexFlags_Core_lamAt_odd
import Theorems.hex_e8.hex_98.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_mul
import Theorems.hex_bd.hex_de.Thm_Formalism_MainNotions_LemmaBAlt_HomD_mul
import Theorems.hex_0f.hex_e3.Thm_Formalism_MainNotions_PlaneGram_Slope_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {LL : Type} [Field LL]
  (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (lam : Tau → DomWeight (P.m + 1))
  (M N : Tau → GL (Fin (P.m + 1)) LL) (embLL : LL →+* ℂ)
namespace Formalism.L2.G.RelativeIndexFlags.Core
theorem _root_.solution (hodd : ∀ (m : ℕ) (lam : Fin (m + 1) → ℤ), Antitone lam → OddFact (K := ℂ) ℤ m lam)
    (hw : WtTie P rfl pos lam) (x : Σ v : Fin P.nV, Fin (P.n' v)) :
    (∀ f ∈ weyl ℤ (P.m + 1) (P.m + 1) le_rfl (nuOf (lamAt (P.lam0 x.1) x.2)),
      ∃ ft ∈ delSq ℤ (P.m + 1) (lam (pos x)), BlockRealisation P pos lam M N embLL x f ft) ∧
    (∀ ft ∈ delSq ℤ (P.m + 1) (lam (pos x)),
      ∃ f ∈ weyl ℤ (P.m + 1) (P.m + 1) le_rfl (nuOf (lamAt (P.lam0 x.1) x.2)), BlockRealisation P pos lam M N embLL x f ft) := by
  obtain ⟨v, s⟩ := x
  have hl0 : P.lam0 v s = (lam (pos ⟨v, s⟩)).w := funext fun i => hw v s i
  have hdel : delSq ℤ (P.m + 1) (lam (pos ⟨v, s⟩)) = weyl ℤ (P.m + 1) (P.m + 1) le_rfl (nuOf (P.lam0 v s)) := by
    unfold delSq; rw [natW_eq, hl0]
  have hsh : (lam (pos ⟨v, s⟩)).detShift = P.lam0 v s (Fin.last P.m) := by rw [detShift_eq, hl0]
  show (∀ f ∈ weyl ℤ (P.m + 1) (P.m + 1) le_rfl (nuOf (lamAt (P.lam0 v) s)), _) ∧
    (∀ ft ∈ delSq ℤ (P.m + 1) (lam (pos ⟨v, s⟩)),
      ∃ f ∈ weyl ℤ (P.m + 1) (P.m + 1) le_rfl (nuOf (lamAt (P.lam0 v) s)), _)
  rw [hdel]
  by_cases hs : Even s.val
  · have hla := lamAt_even (P.lam0 v) s hs
    have hid : ∀ f, BlockRealisation P pos lam M N embLL ⟨v, s⟩ f f := by
      intro f y hy
      show (zAt P rfl pos (mcOf M embLL) y v s).det ^ (eAt P v s) *
        eval (fun a => zAt P rfl pos (mcOf M embLL) y v s a.1 a.2) (map embLL (bl P rfl pos N v s f)) = _
      rw [blk_lhs, even_mat P pos M N embLL v s hs y, hsh]
      unfold eAt
      rw [hla]
    rw [hla]
    exact ⟨fun f hf => ⟨f, hf, hid f⟩, fun f hf => ⟨f, hf, hid f⟩⟩
  · have hla := lamAt_odd (P.lam0 v) s hs
    obtain ⟨hA, hB⟩ := oddZ P.m (P.lam0 v s) (P.dom v s) (hodd _ _ (P.dom v s))
    have hid : ∀ f ft, OddId (P.lam0 v s) ft f → BlockRealisation P pos lam M N embLL ⟨v, s⟩ f ft := by
      intro f ft h y hy
      show (zAt P rfl pos (mcOf M embLL) y v s).det ^ (eAt P v s) *
        eval (fun a => zAt P rfl pos (mcOf M embLL) y v s a.1 a.2) (map embLL (bl P rfl pos N v s f)) = _
      rw [blk_lhs, odd_mat P pos M N embLL v s hs y, hsh]
      have hz : IsUnit (kcOf M N embLL (pos ⟨v, s⟩) * y (pos ⟨v, s⟩)).det := by
        rw [Matrix.det_mul]; exact (gl_map_det embLL _).mul (hy _)
      have h2 := h _ hz
      unfold eAt
      rw [hla]
      exact h2.symm
    rw [hla]
    exact ⟨fun f hf => let ⟨ft, hft, h⟩ := hA f hf; ⟨ft, hft, hid f ft h⟩,
      fun ft hft => let ⟨f, hf, h⟩ := hB ft hft; ⟨f, hf, hid f ft h⟩⟩
end Formalism.L2.G.RelativeIndexFlags.Core
