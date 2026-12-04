-- Prove2me | solution 1 for GlobalTheory.ZH.Shift.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:27.236703+00:00
-- url     : https://prove2.me/submissions/ada1f5f4-293e-4395-9a30-cf46a48da757

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_33.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestQuadraticFormEqPsiValuationMul
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_61.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdaptedBasisTermsAtOtherClassMembers
import Theorems.hex_17.hex_81.Thm_GlobalTheory_ZH_Shift_isBasisB_move
import Theorems.hex_1e.hex_65.Thm_GlobalTheory_ZH_Shift_shift
import Theorems.hex_35.hex_3e.Thm_GlobalTheory_ZH_PsiForm_q_eq_val_mul
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_realExtBilin_tmul
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_realExt_tmul
import Theorems.hex_dd.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_q_shift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.realExtBilin_tmul
attribute [local simp] GlobalTheory.realExt_tmul



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.Shift
open ReciprocityTheory.ChartRestriction.G.DVR IsLocalRing
namespace GlobalTheory.ZH.Shift
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab) (k : ℕ), 1 ≤ k → ∀ (J : Type) [Fintype J] (σ : J → (u.H k).Sec) (cls : J → u.D.toPre.X) (f : J → ∀ α, u.D.toPre.SecB k α), u.Basis l k σ cls f → ∀ (i₀ : J) (α : u.D.toPre.X), (∃ m, α = cls i₀ + k • m) → (Short l.q k α → IsBasisB u.D.toPre (fun i : {i // cls i = cls i₀} => f i α)) ∧ (¬ Short l.q k α → ∃ (a : u.V) (β : u.D.toPre.SecB k α), a ∈ IsLocalRing.maximalIdeal u.V ∧ ∀ j, (f i₀ α).f j = constFn u.D.toPre.P.A.hom _ a * β.f j) := by
  intro hLL o Ω _ _ _ _ S ρ p _ y₀ u l k hk J _ σ cls f ⟨hsh, _, _, _, hfam, _, hB⟩ i₀ α ⟨m, hm⟩
  subst hm
  obtain ⟨ϖ, Q, hϖ, hQ, hlt, hq⟩ := GlobalTheory.ZH.PsiForm.q_eq_val_mul o Ω S ρ p y₀ u l
  have hne : (u.j ϖ : PadicAlgCl p) ≠ 0 := by
    show algebraMap (FractionRing u.V) (PadicAlgCl p) (algebraMap u.V (FractionRing u.V) ϖ) ≠ 0
    rw [map_ne_zero, map_ne_zero_iff _ (IsFractionRing.injective u.V (FractionRing u.V))]
    exact hϖ.ne_zero
  have hc : 0 < -Real.log ‖(u.j ϖ : PadicAlgCl p)‖ := neg_pos.2 (Real.log_neg (norm_pos_iff.2 hne) hlt)
  have hle : ∀ a b, l.q a ≤ l.q b ↔ Q a ≤ Q b := fun a b => by
    rw [hq, hq, mul_le_mul_iff_left₀ hc, Int.cast_le]
  have hs := q_shift hϖ hQ (cls i₀) m k
  have h0 := (hle _ _).1 (hsh i₀ m)
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hnn : 0 ≤ k * Q m + QForm.bOf u.D.toPre Q m (cls i₀) :=
    nonneg_of_mul_nonneg_right (a := (k : ℤ)) (by linarith) hk'
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hnn
  obtain ⟨e, w, he, H⟩ := shift hLL.1.globalFns hϖ u.D hQ k (cls i₀) m n hn
  rw [hn] at hs
  constructor
  · intro hS
    have h1 := (hle _ _).1 (hS (-m))
    rw [smul_neg, add_neg_cancel_right, hs] at h1
    have hn0 : n = 0 := by
      have : (n : ℤ) ≤ 0 := by nlinarith
      omega
    subst hn0
    refine isBasisB_move u.D.toPre e he _ (hB i₀) _ w fun i => ?_
    obtain ⟨s, hs'⟩ := hfam i.1
    obtain ⟨g, hg, hg'⟩ := H (f i.1) s hs'
    rw [pow_zero, _root_.one_mul] at hg'
    exact ⟨g, hg, hg'⟩
  · intro hS
    obtain ⟨s, hs'⟩ := hfam i₀
    obtain ⟨g, -, hg'⟩ := H (f i₀) s hs'
    refine ⟨_, g, ?_, hg'⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      refine hS fun m' => ?_
      rw [add_assoc, ← smul_add]
      refine le_trans ((hle _ _).2 ?_) (hsh i₀ (m + m'))
      rw [hs]; simp
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ ((mem_maximalIdeal _).2 hϖ.not_isUnit) n
      (Nat.pos_of_ne_zero hn0))
end GlobalTheory.ZH.Shift
