-- Prove2me | solution 1 for PositivityTheory.KCo.arch_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:23:26.403152+00:00
-- url     : https://prove2.me/submissions/626ebc28-bec3-4cee-aa65-bb14bb9a3295

import Definitions.hex_7a.hex_cb.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfFree
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Definitions.hex_b2.hex_99.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ContinuousFinId
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_62.hex_6c.Thm_GlobalTheory_LFun_finTens_extZero
import Theorems.hex_66.hex_a4.Thm_GlobalTheory_LFun_infTens_extZero
import Theorems.hex_fc.hex_de.Thm_GlobalTheory_LFun_tens_ext
import Theorems.hex_73.hex_75.Thm_PositivityTheory_KCo_fin_eq_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Characters
open Formalism.L2.Host (HChar IsUnitAt IsUnifAt atFin unif)
end Characters
end GlobalTheory.LFun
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
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Filter Topology
open Formalism.L2.Host (IsUnitAt atFin)
open Neutral.B1 (Ideles localIdele)
open scoped Pointwise TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem solution {χ : Chr F E} (hχ : IsHecke F E χ) {τ : ∀ w : InfinitePlace F, EmbOver E w} {m : InfinitePlace F → ℤ}
    (hm : HasExp τ χ m) (x : Eˣ) (h : ∀ w, locChar χ w (atFin w x) = 1) :
    ∏ w, ((τ w).1 x / ‖(τ w).1 x‖) ^ m w = 1 := by
  set a := Units.map (inclR (F := F) (AF F)).toMonoidHom x with ha
  set f := finId F E (finPr x) with hf
  have hfv : (f : AF F ⊗[F] E) = 1 - extZero F E 1 + extZero F E ((finAdEquiv F E).symm (algebraMap E _ (x : E))) := rfl
  have i1 : infTens F E f = 1 := by
    rw [hfv, map_add, map_sub, map_one, infTens_extZero, infTens_extZero, sub_zero, add_zero]
  have f1 : finTens F E f = finTens F E a := by
    rw [hfv, map_add, map_sub, map_one, finTens_extZero, finTens_extZero, sub_self, zero_add, RingEquiv.symm_apply_eq]
    exact ((toFinAd_tmul 1 (x : E)).trans (by rw [map_one, one_mul])).symm
  have e : ((a / f : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) * f = a := by rw [← Units.val_mul, div_mul_cancel]
  have i2 : infTens F E (a / f : (AF F ⊗[F] E)ˣ) = infTens F E a := by
    have := congrArg (infTens F E) e
    rwa [map_mul, i1, mul_one] at this
  have f2 : finTens F E (a / f : (AF F ⊗[F] E)ˣ) = 1 := by
    have := congrArg (finTens F E) e
    rw [map_mul, f1] at this
    exact ((a.isUnit.map (finTens F E)).mul_left_inj).1 (this.trans (one_mul _).symm)
  have hA : At (evI F) (((a / f : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) - 1) := fun u hu => by
    have hu1 : u.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (hu.trans (map_zero _).symm)
    rw [Algebra.smul_def]
    refine tens_ext ?_ ?_
    · have : infTens F E (algebraMap (AF F) (AF F ⊗[F] E) u) = 0 := by
        change u.1 ⊗ₜ[F] (1 : E) = 0
        rw [hu1, TensorProduct.zero_tmul]
      rw [map_mul, this, zero_mul, map_zero]
    · rw [map_mul, map_sub, f2, map_one, sub_self, mul_zero, map_zero]
  have hc : ∀ w (y : AF F ⊗[F] E), compInf F E w y =
      Algebra.TensorProduct.map (GlobalTheory.AutFunCompare.evW w) (AlgHom.id F E) (infTens F E y) := fun w y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => rfl
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  have hp : ∀ w, piInf (τ w) ((a / f : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) = (τ w).1 x := fun w => by
    change infEmb (τ w) (compInf F E w _) = _
    rw [hc, i2, ← hc]
    change infEmb (τ w) (evInf F w 1 ⊗ₜ[F] (x : E)) = _
    rw [map_one, infEmb_tmul, map_one, one_mul]
  have := hm _ hA
  rw [map_div, hχ.2 x, fin_eq_one hχ.1 x h, div_one] at this
  simp only [hp] at this
  exact this.symm
