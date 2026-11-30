-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FlagDual.coord_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:00:25.285973+00:00
-- url     : https://prove2.me/submissions/da5ccd2b-b6fb-486b-9a30-1254cf3b7188

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_cc.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeFlagFrame
import Theorems.hex_cd.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Num_FlagDual_form_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagDual
variable {O Ω : Type*} [CommRing O] [Field Ω] [Algebra O Ω]
variable {V V₁ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagDual
theorem _root_.solution (w e' : Module.Basis (Fin N) Ω V) (m : Fin N → Ω) (hm : ∀ i, m i ≠ 0)
    (hez : ∀ i j, i < j → w.repr (e' i) j = 0) (hed : ∀ i, w.repr (e' i) i = m i) (r : Fin N) :
    (∀ l, l < r → e'.repr (w l) r = 0) ∧ e'.repr (w r) r = (m r)⁻¹ := by
  have hexp : ∀ l, (∀ j, j < l → e'.repr (w j) r = 0) →
      e'.repr (e' l) r = m l * e'.repr (w l) r := by
    intro l hl
    have h0 : e'.repr (e' l) r = ∑ j, w.repr (e' l) j * e'.repr (w j) r :=
      form_eq_sum w (e'.coord r) (e' l)
    rw [h0, Finset.sum_eq_single l]
    · rw [hed]
    · intro j _ hjl
      rcases lt_or_gt_of_ne hjl with h | h
      · simp [hl j h]
      · simp [hez l j h]
    · simp
  have hlow : ∀ n : ℕ, ∀ l : Fin N, l.val = n → l < r → e'.repr (w l) r = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro l hln hlr
      have h1 := hexp l (fun j hj => ih j.val (by rw [← hln]; exact hj) j rfl (hj.trans hlr))
      have h2 : e'.repr (e' l) r = 0 := by
        simp [Module.Basis.repr_self, Finsupp.single_apply, hlr.ne]
      rw [h2] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left (hm l)
  have hlow' : ∀ l, l < r → e'.repr (w l) r = 0 := fun l hl => hlow _ l rfl hl
  refine ⟨hlow', ?_⟩
  have h1 := hexp r hlow'
  have h2 : e'.repr (e' r) r = 1 := by simp
  rw [h2] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm
end GlobalTheory.CompanionTheory.Ar.Num.FlagDual
