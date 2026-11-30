-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.theorem_S_of_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:07:49.141854+00:00
-- url     : https://prove2.me/submissions/7365e10f-b357-42a3-8591-bf0ab83c0f12

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_54.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalVolumePositivity
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Theorems.hex_20.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_ThA_congr
import Theorems.hex_d5.hex_0a.Thm_Formalism_MainNotions_BridgeLemma_psiAx_gE
import Theorems.hex_8e.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_frame_axioms_bessel_datum
import Theorems.hex_2d.hex_6c.Thm_Formalism_MainNotions_BridgeLemma_local_match_bessel_datum
import Theorems.hex_8b.hex_68.Thm_Formalism_MainNotions_BridgeLemma_interlace_cast
import Theorems.hex_15.hex_f5.Thm_Formalism_MainNotions_BridgeLemma_Nlet_five
import Theorems.hex_90.hex_98.Thm_Formalism_MainNotions_BridgeLemma_k_ge_of_hyp
import Theorems.hex_aa.hex_13.Thm_Formalism_MainNotions_BridgeLemma_typed_places_factor_nonneg
import Theorems.hex_63.hex_33.Thm_Formalism_MainNotions_BridgeLemma_dimPi_nonneg
import Theorems.hex_6a.hex_ac.Thm_Formalism_MainNotions_BridgeLemma_Dstar_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_ec.hex_35.Thm_Formalism_MainNotions_S_ArithAx_toF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.S.LocalFrameAxioms Formalism.MainNotions.LocalBesselAndTopKernel Formalism.QuantumDeterminants NumberField IsDedekindDomain ValuativeRel
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {large₂ : SizeData₂ D} {X : TermTie D} {Cw : ℝ} {Y : ∀ u u', LoopTie D large₂ X u u' Cw} {Z : TermLocs D X}
    {cN : D.what₂.Word → D.what₂.Word → ℝ} {Vm : ValMap D.R.k D.R.rS} {CA CA' Ce₀ Ce C0 C' Cl Cg cb Cu cT CT : ℝ}
    (hCA : 0 ≤ CA) (hForm : SpectralWeightsCM D large₂ X Cw Y Vm) (hThA : admA D CA CA' 5 Vm) (hG : GlobalLatticeMajorantHypothesis D Z cN)
    (hC : ColumnSpaceRanks D Z cN) (hAr : ArithmeticGlobalModelCondition D cN) (hH : hyp D large₂ C0 C' Cl Cg cb Cu cT CT)
    (hgap : ∀ τ, GapAtLeast (epsSH D.R) (lamSH D.R (D.hc τ))
      (CA * (D.R.m : ℝ) ^ ((9 : ℝ) / 2) * (Nlet D 5 * (D.R.r : ℝ) ^ 2 + (D.R.r : ℝ) ^ 3)))
    (s1 : AmplitudeIsBesselCoefficient D large₂ X Cw Y) (s2 : SmoothBigCellSectionsExist D large₂ X Cw Y) (s3 : DensityBound D X Z Ce₀) (s4 : ColumnDominationBound D large₂ X Cw Y Z cN Vm)
    (s5 : ConstantBoundAlt D large₂ X Cw Y Z cN) (hAl : (1 + eSum D Ce₀) * Real.exp (8 * qS D) ≤ 1 + eSum D Ce) : Conclusion1 D CA CA' Ce := by
  intro u u' hne
  have hT : 0 < Tr D u := Nat.cast_pos.2 (D.mem u).A.T_prime.pos
  have hT' : 0 < Tr D u' := Nat.cast_pos.2 (D.mem u').A.T_prime.pos
  obtain ⟨f, hf⟩ := s1 u u' hne hT hT'
  obtain ⟨hS1, _, hEq⟩ := hForm u u' hne hT hT' f hf
  refine ⟨hS1.of_norm, ?_⟩
  intro x L hx hL hcut hsm hTh
  have hk := k_ge_of_hyp hH
  obtain ⟨_, _, _, _, _, _, hI, hne', hmod, _, _, _, _, hTg⟩ := hH.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hv, _⟩ := hH.2.1
  obtain ⟨δ, M, hA, hG1, hG2, hG3, hG4⟩ := hG hk
  obtain ⟨L0, hL0, hLat, hLa, hrest⟩ := hAr hk δ M hA hG1 hG3 hG4
  have hmd : (D.mem u).A.T ≡ (D.mem u').A.T [MOD (Lat.gS D) ^ 2] :=
    ((hmod u).2 : _ = _).trans ((hmod u').2 : _ = _).symm
  have hcop : ∀ w : D.what₂.Word, Nat.Coprime (D.mem w).A.T (Lat.gS D) := fun w =>
    Nat.Coprime.mul_right
      ((Nat.coprime_primes (D.mem w).A.T_prime (D.host.g_prime 0)).2 (hTg w).1)
      ((Nat.coprime_primes (D.mem w).A.T_prime (D.host.g_prime 1)).2 (hTg w).2)
  obtain ⟨hKd, hcW⟩ := hrest u u' (D.mem u).A.T_prime.pos (D.mem u').A.T_prime.pos hmd (hcop u) (hcop u')
  have hcnt := hC hk δ M hA u u' hmd
  obtain ⟨cW, hcW0, hcWid⟩ := hcW hcnt.1
  obtain ⟨ϖ, Dsup, hϖ, hD1, hD2, hDe, hDb⟩ := s3 δ M hA u u'
  obtain ⟨Kd, hAx, hK, he0, he1⟩ := hKd Dsup hD1 hD2
  obtain ⟨ι, hι, c, hRows, hle⟩ := s4 u u' hne hT hT' f hf δ M hA hmd hG2 hcnt ϖ Dsup hϖ (by linarith) hDb L0 Kd hL0
    (hAx.2.1 _ le_rfl) (hK _ le_rfl) cW hcW0 hcWid
  choose μsec hsec using s2 u u' hT hT'
  have hN : Nlet D 5 = NA D := Nlet_five D
  have hN0 : 0 ≤ NA D := by
    unfold NA; positivity
  have hThe : ThS D CA CA (Nlet D 5) (Tr D u) (Tr D u') (gE D) x L0 = ThA D CA u u' x L := by
    rw [ThA_congr hL hL0, hN]; rfl
  have hA' := hThA (gE D) (Tr D u) (Tr D u') x L0 Kd (fun v => localBesselDatumAtRealPlace (Y u u') hT hT' v) f μsec ι c (by norm_num) hv
    (psiAx_gE D) hLat (frame_axioms_bessel_datum (Y u u') hT hT' hL0) hAx.toF
    (fun v => ⟨local_match_bessel_datum (Y u u') hT hT' hx v, (hf v).1, hsec v⟩)
    (fun v => by
      rw [(hx v).1, (hx v).2.1, (hx v).2.2]
      exact ⟨interlace_cast (dimS_eq D.R) _ _ _ _ (hI u v), interlace_cast (dimS_eq D.R) _ _ _ _ (hI u' v)⟩)
    (fun v => by rw [(hx v).2.1, (hx v).2.2]; exact hne' u u' hne v)
    (fun v => by rw [(hx v).1]; exact hgap v)
    (fun v => by rw [(hx v).2.1, (hx v).2.2]; exact (hcut v).1)
    (fun v => by
      obtain ⟨_, _, h3, h4, h5⟩ := hcut v
      rw [hN]
      refine ⟨h3, ?_, h4, h5⟩
      have : 0 ≤ NA D ^ 3 / 2 := by positivity
      linarith)
    (fun v => by rw [hN]; exact (hcut v).2.1)
    (by rw [hThe, ← Real.rpow_natCast]; exact hsm)
    (by rw [hThe]; exact hTh) hRows
  rw [hThe] at hA'
  have hprod : ∏ i ∈ Finset.Icc 1 (D.R.rS + 1), (1 + Kd.e i) = Dsup := by
    rw [Finset.prod_Icc_succ_top (by omega), he1, Finset.prod_eq_one, one_mul]
    intro i hi
    rw [he0 i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2, add_zero]
  rw [hprod] at hA'
  have h5 := s5 u u' hne hT hT' f hf δ M hA hcnt L0 hL0 hLat hLa cW hcW0 hcWid μsec hsec

  set Th := ThA D CA u u' x L with hThdef
  have hpow : 0 ≤ (CA / Th) ^ D.R.f := by
    have : Even D.R.f := ⟨D.R.n, by unfold Ranks.f; ring⟩
    exact this.pow_nonneg _
  have hr0 : (0 : ℝ) ≤ (D.R.rS : ℝ) + 1 := by positivity
  set A : ℝ := (1 + CA * ((D.R.rS : ℝ) + 1) * (CA / Th) ^ D.R.f) * Dsup with hAdef
  have hA1 : 0 ≤ 1 + CA * ((D.R.rS : ℝ) + 1) * (CA / Th) ^ D.R.f := by positivity
  have hA0 : 0 ≤ A := mul_nonneg hA1 (by linarith)
  set dd : ℝ := (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar with hdd
  have hdd0 : 0 ≤ dd := div_nonneg (by positivity) (Dstar_pos D).le
  set q : ℝ := (D.duS u : ℝ) / dimPi (hc := D.hcW) u with hq
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (dimPi_nonneg D u)
  set S : ℝ := (∑' q, formTerm (Y u u') hT hT' Vm f q).re with hSdef
  set E : ℝ := Real.exp (8 * qS D) with hEdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hchain : ENNReal.ofReal (q * S) ≤ ENNReal.ofReal (A * (E * dd)) := by
    rw [ENNReal.ofReal_mul hq0, ENNReal.ofReal_mul hA0]
    calc ENNReal.ofReal q * ENNReal.ofReal S
        ≤ ENNReal.ofReal q * (ENNReal.ofReal cW * (ENNReal.ofReal A * _)) :=
          mul_le_mul' le_rfl (hle.trans (mul_le_mul' le_rfl hA'))
      _ = ENNReal.ofReal A * (ENNReal.ofReal (q * cW) * _) := by
          rw [ENNReal.ofReal_mul hq0]; ring
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (E * dd) := mul_le_mul' le_rfl h5
  have hreal : q * S ≤ A * (E * dd) := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA0 (mul_nonneg hE0 hdd0))).1 hchain
  have hDal : Dsup * E ≤ 1 + eSum D Ce := le_trans (mul_le_mul_of_nonneg_right hDe hE0) hAl
  have hreal' : q * S ≤ (1 + CA * ((D.R.rS : ℝ) + 1) * (CA / Th) ^ D.R.f) * (1 + eSum D Ce) * dd := by
    calc q * S ≤ A * (E * dd) := hreal
      _ = (1 + CA * ((D.R.rS : ℝ) + 1) * (CA / Th) ^ D.R.f) * (Dsup * E) * dd := by rw [hAdef]; ring
      _ ≤ (1 + CA * ((D.R.rS : ℝ) + 1) * (CA / Th) ^ D.R.f) * (1 + eSum D Ce) * dd := by
          apply mul_le_mul_of_nonneg_right _ hdd0
          exact mul_le_mul_of_nonneg_left hDal hA1
  have hre : gaG D * (∑' P, gsFam D u u' P).re = q * S := by
    have := congrArg Complex.re hEq
    rwa [Complex.re_ofReal_mul, Complex.re_ofReal_mul] at this
  have hgs : genScal D u u' =
      (∏ᶠ p ∈ typedPl D, (1 + 3 / (Ideal.absNorm p.asIdeal : ℝ))) * (gaG D * (∑' P, gsFam D u u' P).re) := by
    unfold genScal gsFam
    rw [mul_assoc]
  rw [hgs, hre, Real.rpow_natCast]
  have hf3 := typed_places_factor_nonneg D
  calc (∏ᶠ p ∈ typedPl D, (1 + 3 / (Ideal.absNorm p.asIdeal : ℝ))) * (q * S)
      ≤ (∏ᶠ p ∈ typedPl D, (1 + 3 / (Ideal.absNorm p.asIdeal : ℝ))) *
          ((1 + CA * ((D.R.rS : ℝ) + 1) * (CA / Th) ^ D.R.f) * (1 + eSum D Ce) * dd) :=
        mul_le_mul_of_nonneg_left hreal' hf3
    _ = _ := by rw [hdd]; ring
end Formalism.MainNotions.BridgeLemma
