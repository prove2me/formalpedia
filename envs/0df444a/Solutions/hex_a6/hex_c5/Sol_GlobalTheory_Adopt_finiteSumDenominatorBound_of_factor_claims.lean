-- Prove2me | solution 1 for GlobalTheory.Adopt.finiteSumDenominatorBound_of_factor_claims
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:57:49.423549+00:00
-- url     : https://prove2.me/submissions/4dfe4fd4-3559-4f26-8c34-c5a29144ac4e

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_66.hex_6a.Def_Formalism_PairingDivisors_PairingDivisorProofs_ValAdd
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_c6.hex_fe.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetBoundsProofs_NormEqOneOfNotMem
import Definitions.hex_10.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TwistedLatticeNaturality
import Definitions.hex_cc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthogonalSumCoefficientLatticeIsLatticeAndDual
import Definitions.hex_92.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinClAndGamOrd
import Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryConjSplitSupportedFiniteAdelicPoi
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Definitions.hex_33.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSumDenominatorBoundOfFactorClaims
import Theorems.hex_7d.hex_f7.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_core_loss
import Theorems.hex_b9.hex_9f.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_deltaForm_sum
import Theorems.hex_a1.hex_a2.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_exists_den
import Theorems.hex_13.hex_34.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_finite_index
import Theorems.hex_c1.hex_83.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_finite_stabUR
import Theorems.hex_f0.hex_32.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_gam_ne
import Theorems.hex_5d.hex_f1.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_loss_comb
import Theorems.hex_42.hex_85.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_loss_mul
import Theorems.hex_57.hex_c5.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_loss_sum
import Theorems.hex_b0.hex_f8.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_psiC_sum
import Theorems.hex_21.hex_b4.Thm_DenominatorLossAdditivity_GlobalTheory_CompanionTheory_FinDen_vCore_lin
import Theorems.hex_5f.hex_9e.Thm_Formalism_L2_DIV_delAtr_isLattice
import Theorems.hex_e3.hex_ea.Thm_GlobalTheory_FunObj_isSelfDualE_latOf
import Theorems.hex_0f.hex_73.Thm_GlobalTheory_SumSize_LossLe_mono
import Theorems.hex_da.hex_6d.Thm_GlobalTheory_TestLat_SumLat_idx_nonempty
import Theorems.hex_d7.hex_65.Thm_GlobalTheory_TestLat_SumLat_isLattice_sumLat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace DenominatorLossAdditivity
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
namespace GlobalTheory.CompanionTheory.FinDen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Test
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
set_option maxHeartbeats 1600000
open Classical
theorem exists_intMod_levelPrimePow_eq_add_mul (ch : Choice R) {t : T} {w : PlL D} {B : ℝ} (hB : 0 ≤ B) (hO : ∀ a, ch.S.SumOK t (ch.Phi a))
    {X' : InfinitePlace D.what₂.LL → Matrix (Fin ch.n) (Fin ch.n) ℂ} {M : Submodule (𝓞 D.what₂.LL) (Fin ch.n → D.what₂.LL)}
    (hM : IsTestLat ch.G ch.rp ch.n ch.e X' M) (Fx : A.fam.amb.FR t) (y : Fin ch.n → D.what₂.LL)
    (hy : ∀ a, D.what₂.embLL (y a) = vK ch t Fx a)
    (hb : ∀ (Φ : ch.G.Datum) (cl : ch.G.ClPlus), ch.S.SumOK t Φ → ∀ u ∈ wLat ch.G (ch.rp.lat cl),
      LossLe w (ch.S.sAA * ch.S.vCore t Φ (psiC (ch.rp.delta cl u)) (ch.S.formC t (R.jX t Fx))) B) :
    ∃ s : D.what₂.LL, s ≠ 0 ∧ (vw w s : ℝ) ≤ B ∧ s • y ∈ M := by
  obtain ⟨i0⟩ := GlobalTheory.TestLat.SumLat.idx_nonempty (LaP ch.G)
  haveI : Finite (TestIx ch.G) := Finite.of_injective (fun c => ch.e.symm (c, i0))
    fun _ _ h => congrArg Prod.fst (ch.e.symm.injective h)
  haveI := Fintype.ofFinite (TestIx ch.G)
  have hlat : Submodule.IsLattice D.what₂.LL (formLat ch.G ch.rp ch.e) :=
    GlobalTheory.TestLat.SumLat.isLattice_sumLat _ _ _ fun c =>
      delAtr_isLattice (emb D) (LaP ch.G) _ (isSelfDualE_latOf ch.G (ch.rp.x c.2)).1
  have key : ∀ x ∈ formLat ch.G ch.rp ch.e, y ⬝ᵥ x = 0 ∨ -B ≤ (vw w (y ⬝ᵥ x) : ℝ) := by
    intro x hx
    have e1 : ∑ a, D.what₂.embLL (x a) * vK ch t Fx a =
        ∑ c : TestIx ch.G, ∑ i, D.what₂.embLL (x (ch.e.symm (c, i))) * vK ch t Fx (ch.e.symm (c, i)) := by
      rw [← Equiv.sum_comp ch.e.symm, Fintype.sum_prod_type]
    have hl : LossLe w (∑ a, D.what₂.embLL (x a) * vK ch t Fx a) B := by
      rw [e1]
      refine loss_sum _ _ fun c _ => ?_
      have hc : valAt (LaP ch.G) ch.e c x ∈ wLat ch.G (ch.rp.lat c.2) := (Submodule.mem_iInf _).1 hx c
      have hSO : ch.S.SumOK t c.1 := by
        have h := hO (ch.e.symm (c, i0))
        have e : ch.Phi (ch.e.symm (c, i0)) = c.1 := by
          simp only [Choice.Phi, datumOf, Equiv.apply_symm_apply]
        rwa [e] at h
      have hval : valAt (LaP ch.G) ch.e c x = ∑ i, x (ch.e.symm (c, i)) • bVV D.what₂.LL (LaP ch.G) i := by
        simp [valAt, Module.Basis.equivFun_symm_apply, LinearMap.funLeft_apply]
      have hlin := vCore_lin hSO Finset.univ (fun i => D.what₂.embLL (x (ch.e.symm (c, i))))
        (fun i => psiC (ch.rp.delta c.2 (bVV D.what₂.LL (LaP ch.G) i)))
        (psiC (ch.rp.delta c.2 (valAt (LaP ch.G) ch.e c x))) (ch.S.formC t (R.jX t Fx)) (fun β cc => by
          refine psiC_sum _ _ _ _ _ ?_
          rw [hval]
          exact deltaForm_sum _ _ _ _ _ (finite_index _ _ _ _ (finite_stabUR _ (gam_ne hSO cc))) _ _ _)
      have e2 : ∑ i, D.what₂.embLL (x (ch.e.symm (c, i))) * vK ch t Fx (ch.e.symm (c, i)) =
          ch.S.sAA * ch.S.vCore t c.1 (psiC (ch.rp.delta c.2 (valAt (LaP ch.G) ch.e c x))) (ch.S.formC t (R.jX t Fx)) := by
        rw [hlin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e3 : vK ch t Fx (ch.e.symm (c, i)) =
            ch.S.sAA * ch.S.vCore t c.1 (psiC (ch.rp.delta c.2 (bVV D.what₂.LL (LaP ch.G) i))) (ch.S.formC t (R.jX t Fx)) := by
          show ch.S.sAA * ch.S.vCore t (datumOf ch.e (ch.e.symm (c, i))) (psiC (psi ch.rp ch.e (ch.e.symm (c, i))))
            (ch.S.formC t (R.jX t Fx)) = _
          simp only [datumOf, psi, Equiv.apply_symm_apply]
        rw [e3]
        ring
      rw [e2]
      exact hb c.1 c.2 hSO _ hc
    obtain ⟨y', e, h⟩ := hl
    have e2 : y' = y ⬝ᵥ x := D.what₂.embLL.injective (by
      rw [e, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, hy, mul_comm])
    rwa [e2] at h
  obtain ⟨s, hs, hv, hm⟩ := exists_den w _ hlat.fg y B hB key
  exact ⟨s, hs, hv, hM.2 ▸ hm⟩
end Test
end GlobalTheory.CompanionTheory.FinDen
end
end
end DenominatorLossAdditivity
end
section
namespace DenominatorLossAdditivity
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
namespace GlobalTheory.CompanionTheory.FinDen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Main
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
set_option maxHeartbeats 1600000
theorem fin_at (F : Face D A) (ch : Choice R) (C b : ℝ) (hO : ∀ t a, ch.S.SumOK t (ch.Phi a)) (hD : DepthAt ch)
    (hS : FinScalAt ch (C / 16) b) (hC : FinCoefAt ch (C / 16) b) (hDt : FinDatAt ch (C / 16) b) (hG : FinGamAt ch (C / 16) b)
    (hT : FinTopAt ch (C / 16) b) (hR : FinRowAt ch (C / 16) b) (hP : FinPairAt ch (C / 16) b) (hΨ : FinPsiAt ch)
    (hF : FinFormAt F ch (C / 16) b) : FinAt F ch C b := by
  obtain ⟨dS, lS, hS⟩ := hS
  obtain ⟨dC, lC, hC⟩ := hC
  obtain ⟨dD, lD, hDt⟩ := hDt
  obtain ⟨dG, lG, hG⟩ := hG
  obtain ⟨dT, lT, hT⟩ := hT
  obtain ⟨dR, lR, hR⟩ := hR
  obtain ⟨dP, lP, hP⟩ := hP
  obtain ⟨dF, lF, hF⟩ := hF
  have hm1 : (1 : ℝ) ≤ D.R.m := by
    have := D.R.two_le_m
    exact_mod_cast (by omega : 1 ≤ D.R.m)
  have hL := loss_comb hm1 lS lC lD lG lT lR lF lP
  have e : (D.R.m : ℝ) * bOne ch.G C b / 2 = 8 * D.R.m * bOne ch.G (C / 16) b := by
    simp only [bOne]
    ring
  refine ⟨_, e ▸ hL, ?_⟩
  intro X' M hM t w hw x hx y hy
  refine exists_intMod_levelPrimePow_eq_add_mul ch (hL.1 w) (hO t) hM (formOf F t x) y hy fun Φ cl hSO u hu => ?_
  have core := core_loss ch hSO (fun β hβ => (hD t Φ β hβ).1) (hC t w hw Φ) (hDt t w hw Φ) (hG t w Φ) (hT t w hw Φ) (hR t w hw Φ)
    (hP w) (psiC (ch.rp.delta cl u)) (fun z => hΨ w cl u hu z) (ch.S.formC t (R.jX t (formOf F t x))) (fun z => hF t w x hx z)
  exact LossLe.mono (loss_mul (hS w) core) (le_of_eq (by ring))
end Main
end GlobalTheory.CompanionTheory.FinDen
end
end
end DenominatorLossAdditivity
end
section
namespace DenominatorLossAdditivity
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
namespace GlobalTheory.CompanionTheory.FinDen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Main
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
set_option maxHeartbeats 1600000
theorem fin_of_factors : SumOKK → DepthK → FinScalK → FinCoefK → FinDatK → FinGamK → FinTopK → FinRowK → FinPairK → FinPsiK →
    FinFormK → FinK := by
  rintro ⟨a0, hO⟩ ⟨a1, hD⟩ ⟨a2, hS⟩ ⟨a3, hC⟩ ⟨a4, hDt⟩ ⟨a5, hG⟩ ⟨a6, hT⟩ ⟨a7, hR⟩ ⟨a8, hP⟩ ⟨a9, hΨ⟩ ⟨a10, hF⟩
  refine ⟨a0 ⊔ a1 ⊔ a2 ⊔ a3 ⊔ a4 ⊔ a5 ⊔ a6 ⊔ a7 ⊔ a8 ⊔ a9 ⊔ a10, fun CF hCF => ?_⟩
  simp only [sup_le_iff] at hCF
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hCF
  obtain ⟨c1, hD⟩ := hD CF h1
  obtain ⟨c2, hS⟩ := hS CF h2
  obtain ⟨c3, hC⟩ := hC CF h3
  obtain ⟨c4, hDt⟩ := hDt CF h4
  obtain ⟨c5, hG⟩ := hG CF h5
  obtain ⟨c6, hT⟩ := hT CF h6
  obtain ⟨c7, hR⟩ := hR CF h7
  obtain ⟨c8, hP⟩ := hP CF h8
  obtain ⟨c9, hΨ⟩ := hΨ CF h9
  obtain ⟨c10, hF⟩ := hF CF h10
  refine ⟨16 * (c1 ⊔ c2 ⊔ c3 ⊔ c4 ⊔ c5 ⊔ c6 ⊔ c7 ⊔ c8 ⊔ c9 ⊔ c10), fun ε C hCC => ?_⟩
  have hCC' : c1 ⊔ c2 ⊔ c3 ⊔ c4 ⊔ c5 ⊔ c6 ⊔ c7 ⊔ c8 ⊔ c9 ⊔ c10 ≤ C / 16 := by linarith
  simp only [sup_le_iff] at hCC'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩ := hCC'
  obtain ⟨x0, hO⟩ := hO ε CF h0
  obtain ⟨x1, hD⟩ := hD ε (C / 16) k1
  obtain ⟨x2, hS⟩ := hS ε (C / 16) k2
  obtain ⟨x3, hC⟩ := hC ε (C / 16) k3
  obtain ⟨x4, hDt⟩ := hDt ε (C / 16) k4
  obtain ⟨x5, hG⟩ := hG ε (C / 16) k5
  obtain ⟨x6, hT⟩ := hT ε (C / 16) k6
  obtain ⟨x7, hR⟩ := hR ε (C / 16) k7
  obtain ⟨x8, hP⟩ := hP ε (C / 16) k8
  obtain ⟨x9, hΨ⟩ := hΨ ε (C / 16) k9
  obtain ⟨x10, hF⟩ := hF ε (C / 16) k10
  refine ⟨x0 ⊔ x1 ⊔ x2 ⊔ x3 ⊔ x4 ⊔ x5 ⊔ x6 ⊔ x7 ⊔ x8 ⊔ x9 ⊔ x10, fun D large₂ he hx Γ _ _ Pl0 T A Ks _ _ _ R F s ch i j k => ?_⟩
  simp only [sup_le_iff] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨y0, y1⟩, y2⟩, y3⟩, y4⟩, y5⟩, y6⟩, y7⟩, y8⟩, y9⟩, y10⟩ := hx
  exact fin_at F ch C large₂.sc.b (hO D large₂ he y0 Γ Pl0 T A Ks R F s ch i j) (hD D large₂ he y1 Γ Pl0 T A Ks R F s ch i j k)
    (hS D large₂ he y2 Γ Pl0 T A Ks R F s ch i j k) (hC D large₂ he y3 Γ Pl0 T A Ks R F s ch i j k)
    (hDt D large₂ he y4 Γ Pl0 T A Ks R F s ch i j k) (hG D large₂ he y5 Γ Pl0 T A Ks R F s ch i j k)
    (hT D large₂ he y6 Γ Pl0 T A Ks R F s ch i j k) (hR D large₂ he y7 Γ Pl0 T A Ks R F s ch i j k)
    (hP D large₂ he y8 Γ Pl0 T A Ks R F s ch i j k) (hΨ D large₂ he y9 Γ Pl0 T A Ks R F s ch i j k)
    (hF D large₂ he y10 Γ Pl0 T A Ks R F s ch i j k)
end Main
end GlobalTheory.CompanionTheory.FinDen
end
end
end DenominatorLossAdditivity
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
theorem solution : SumOKK → DepthK → FinScalK → FinCoefK → FinDatK → FinGamK → FinTopK → FinRowK → FinPairK → FinPsiK → FinFormK → FinK := by
  first | exact @DenominatorLossAdditivity.GlobalTheory.CompanionTheory.FinDen.fin_of_factors | exact DenominatorLossAdditivity.GlobalTheory.CompanionTheory.FinDen.fin_of_factors | (intros; apply DenominatorLossAdditivity.GlobalTheory.CompanionTheory.FinDen.fin_of_factors <;> assumption)
