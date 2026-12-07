-- Prove2me | solution 1 for GlobalTheory.SplitCorr.match_pos
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:54:39.494603+00:00
-- url     : https://prove2.me/submissions/9801cbe9-c87a-4fdc-b28a-1512982d79da

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_ee.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuaMatchingConjugatePrime
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftTransferHeckePolySplitPrime
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_a8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceUniformiserIdeleValueUnramifiedChar
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_48.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeOfMemPartW
import Theorems.hex_1f.hex_55.Thm_GlobalTheory_GoodPrimes_isConjPl_iff
import Theorems.hex_59.hex_7f.Thm_GlobalTheory_Hk3_ConjMatch_conj_conj
import Theorems.hex_ec.hex_55.Thm_GlobalTheory_Hk3_ConjMatch_match_conj
import Theorems.hex_4d.hex_23.Thm_GlobalTheory_Hk3_SplitMatch_dualC_splitC
import Theorems.hex_a8.hex_68.Thm_GlobalTheory_Hk3_SplitMatch_exists_data
import Theorems.hex_18.hex_77.Thm_GlobalTheory_Hk3_SplitMatch_exists_isIdemAt
import Theorems.hex_a9.hex_34.Thm_GlobalTheory_Hk3_SplitMatch_match_split
import Theorems.hex_e5.hex_f8.Thm_GlobalTheory_Hk3_SplitMatch_unr
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_f8.hex_be.Thm_GlobalTheory_LFun_compAt_ext
import Theorems.hex_73.hex_09.Thm_GlobalTheory_LFun_compAt_singleAt
import Theorems.hex_7f.hex_f6.Thm_GlobalTheory_LFun_finPart_of_isPrimeIdem
import Theorems.hex_24.hex_66.Thm_GlobalTheory_LFun_finSingle_ne
import Theorems.hex_1f.hex_7f.Thm_GlobalTheory_LFun_finSingle_self
import Theorems.hex_1c.hex_1e.Thm_GlobalTheory_LFun_finTens_locIdele
import Theorems.hex_fb.hex_67.Thm_GlobalTheory_LFun_infTens_locIdele
import Theorems.hex_d9.hex_58.Thm_GlobalTheory_LFun_singleAt_mem_intAE
import Theorems.hex_44.hex_85.Thm_GlobalTheory_LFun_singleAt_mul
import Theorems.hex_55.hex_f1.Thm_GlobalTheory_Mem_EtaTilde_idF_norm
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_PlaceIdem_parts_inj
import Theorems.hex_fb.hex_b4.Thm_GlobalTheory_SplitUnifIdele_value_eq_val
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
namespace GlobalTheory.SplitCorr
section Place
open GlobalTheory.Hk3 GlobalTheory.LFun
variable {D : D7}
theorem absNorm_conjPl (P : Pl D.host.E) : Ideal.absNorm (Formalism.DivisionValues.conjPl P).asIdeal = Ideal.absNorm P.asIdeal := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr
    (Ideal.quotientEquiv P.asIdeal (Formalism.DivisionValues.conjPl P).asIdeal (Formalism.DivisionValues.cO D.host.E) rfl).toEquiv).symm
end Place
end GlobalTheory.SplitCorr
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
namespace GlobalTheory.SplitCorr
section Place
open GlobalTheory.Hk3 GlobalTheory.LFun
variable {D : D7}
theorem chi_conj {χ : (AE D)ˣ →* Circle} {n : ℕ} (hR : Formalism.L2.Theta.ResEta D χ n) (y : (AE D)ˣ) :
    χ (Units.map (cA D).toMonoidHom y) = (χ y)⁻¹ := by
  obtain ⟨⟨η, hη⟩, hall⟩ := hR
  have hprod : y * Units.map (cA D).toMonoidHom y =
      idF D (Units.map (Algebra.norm (AF D.host.F) : AE D →* AF D.host.F) y) := by
    apply Units.ext
    rw [GlobalTheory.Mem.EtaTilde.idF_norm]
    rfl
  have h1 : χ y * χ (Units.map (cA D).toMonoidHom y) = 1 := by
    rw [← map_mul, hprod, hall η hη, hη.2.2.1, one_pow]
  exact eq_inv_of_mul_eq_one_right h1
end Place
end GlobalTheory.SplitCorr
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
namespace GlobalTheory.SplitCorr
section Place
open GlobalTheory.Hk3 GlobalTheory.LFun
variable {D : D7}
theorem unrAt_of_unrPl {w : HeightOneSpectrum (𝓞 D.host.E)} {e : AE D} (he : Formalism.L2.NTheta.IsIdemAt e w)
    {χ : (AE D)ˣ →* Circle} (h : UnrPl w χ) : UnrAt χ w := by
  intro y hy
  have hP : IsPrimeIdem w e (e + cA D e) := Or.inl ⟨he, rfl⟩
  have hf := finPart_of_isPrimeIdem hP
  have hc : ∀ (y : (w.adicCompletion D.host.E)ˣ) u, compAt D.host.F u (finPart D (locIdele D.host.F w y : AE D)) =
      Neutral.B1.finiteSingle D.host.E w y u := fun y u =>
    congrArg (fun z : FiniteAdeleRing (𝓞 D.host.E) D.host.E => z u) (finTens_locIdele (F := D.host.F) w y)
  have hint : ∀ y : (w.adicCompletion D.host.E)ˣ, Valued.v (y : w.adicCompletion D.host.E) = 1 →
      finPart D (e * (locIdele D.host.F w y : AE D)) ∈ intAE D := fun y hy => by
    rw [RingHom.map_mul, hf, singleAt_mul, one_mul, hc, finSingle_self]
    exact singleAt_mem_intAE hy.le
  have h1 : χ (locIdele D.host.F w y) = 1 := by
    refine GlobalTheory.Hk3.SplitMatch.unr he h _ ?_ (hint y hy) ?_
    · refine GlobalTheory.PlaceIdem.parts_inj D _ _ ?_ (compAt_ext fun u => ?_)
      · rw [RingHom.map_mul, show infPart D (locIdele D.host.F w y : AE D) = 1 from infTens_locIdele w y, mul_one]
      · rw [RingHom.map_mul, RingHom.map_mul, hc, RingHom.map_sub, RingHom.map_one, RingHom.map_sub, RingHom.map_one, hf]
        by_cases hu : u = w
        · subst hu
          rw [compAt_singleAt, sub_self, zero_mul]
        · rw [finSingle_ne hu, mul_one]
    · rw [← map_inv]
      refine hint _ ?_
      rw [Units.val_inv_eq_inv_val, map_inv₀, show Valued.v (y : w.adicCompletion D.host.E) = 1 from hy, inv_one]
  exact (congrArg Circle.toUnits h1).trans (map_one _)
end Place
end GlobalTheory.SplitCorr
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory GlobalTheory.SplitCorr
open GlobalTheory.Hk3 GlobalTheory.LFun
variable {D : D7}
theorem solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hW : IsWeilDatumO ψ S T χS χT om) (hs : Formalism.MainNotions.SchurIrreducible.IsSplit (E := D.host.E) (w.under (𝓞 D.host.F)))
    (hc : Formalism.DivisionValues.conjPl w ≠ w) (hS : UnrPl w χS) (hT : UnrPl w χT) (hS' : UnrPl (Formalism.DivisionValues.conjPl w) χS)
    (hT' : UnrPl (Formalism.DivisionValues.conjPl w) χT) {t : ℕ} (hr : S.rank = T.rank + t) :
    VacFix ψ om w ∧ (∀ V : HSp D, ∀ k ≤ V.rank, IsLab V w (dualLab (splitLab V.rank k))) ∧ ∀ k ≤ S.rank,
      Match ψ om w (dualC (Finsupp.single (dualLab (splitLab S.rank k)) 1))
        (∑ j ∈ Finset.range (T.rank + 1), Finsupp.single (dualLab (splitLab T.rank j))
          (if j ≤ k then (Ideal.absNorm w.asIdeal : ℂ) ^ ((T.rank - j) * (k - j)) *
            (Formalism.L2.Col.gaussBin (Ideal.absNorm w.asIdeal) t (k - j) : ℂ) *
            ((val (F := D.host.F) χT w : ℂ)⁻¹ * (Real.sqrt (Ideal.absNorm w.asIdeal) : ℂ) ^ T.rank)⁻¹ ^ k *
            ((val (F := D.host.F) χS w : ℂ)⁻¹ * (Real.sqrt (Ideal.absNorm w.asIdeal) : ℂ) ^ S.rank) ^ j else 0)) := by
  obtain ⟨e₀, he₀⟩ := GlobalTheory.Hk3.SplitMatch.exists_isIdemAt hc
  obtain ⟨e, ϖ, x, he, h1, h2, hx, hval⟩ :=
    GlobalTheory.SplitUnifIdele.value_eq_val D _ w rfl hs χS (unrAt_of_unrPl he₀ hS)
  have hfix := (GlobalTheory.Hk3.SplitMatch.match_split ψ S T χS χT om w hW hc hS hT).1
  refine ⟨hfix, fun V k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨_, R, _, -, -, a, -⟩ := GlobalTheory.Hk3.SplitMatch.exists_data he h1 h2 V
    exact ⟨_, a k hk⟩
  have hcc := GlobalTheory.Hk3.ConjMatch.conj_conj w
  have he' : Formalism.L2.NTheta.IsIdemAt (cA D e) (Formalism.DivisionValues.conjPl w) :=
    (GlobalTheory.IdemSupport.supported_group_and_prime_idempotents S).2.2.2 w _ e he (GlobalTheory.GoodPrimes.isConjPl_iff.2 rfl)
  have h1' : Formalism.DivisionValues.cO D.host.E ϖ ∈ (Formalism.DivisionValues.conjPl w).asIdeal := Ideal.mem_map_of_mem _ h1
  have h2' : Formalism.DivisionValues.cO D.host.E ϖ ∉ (Formalism.DivisionValues.conjPl w).asIdeal ^ 2 := fun h => h2 (by
    rw [show (Formalism.DivisionValues.conjPl w).asIdeal = w.asIdeal.map (Formalism.DivisionValues.cO D.host.E) from rfl, ← Ideal.map_pow,
      Ideal.mem_map_of_equiv] at h
    obtain ⟨y, hy, e⟩ := h
    rwa [← (Formalism.DivisionValues.cO D.host.E).injective e])
  have hx' : ((Units.map (cA D).toMonoidHom x : (AE D)ˣ) : AE D) =
      cA D e * incA D ((Formalism.DivisionValues.cO D.host.E ϖ : 𝓞 D.host.E) : D.host.E) + (1 - cA D e) := by
    show cA D (x : AE D) = _
    rw [hx, RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one]
    rfl
  have hM := ((GlobalTheory.Hk3.SplitMatch.match_split ψ S T χS χT om _ hW (by rw [hcc]; exact hc.symm) hS' hT').2
    _ _ _ t he' h1' h2' hx').2 hr k hk
  rw [((GlobalTheory.Hk3.ConjMatch.match_conj ψ S T χS χT om w hW).2 hfix).2, GlobalTheory.Hk3.SplitMatch.dualC_splitC,
    chi_conj hW.resS, chi_conj hW.resT, Circle.coe_inv, Circle.coe_inv, hval χS (unrAt_of_unrPl he hS),
    hval χT (unrAt_of_unrPl he hT), absNorm_conjPl] at hM
  rwa [show dualC (Finsupp.single (splitLab S.rank k) 1) = Finsupp.single (dualLab (splitLab S.rank k)) 1 from
    Finsupp.mapDomain_single] at hM
