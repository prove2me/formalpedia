-- Prove2me | solution 1 for GlobalTheory.SplitLinear.law_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:17:48.131722+00:00
-- url     : https://prove2.me/submissions/e5b2971b-8c6b-4ccd-9773-d6e34143ac7d

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_SplitLinear_Law_congr
import Theorems.hex_e2.hex_91.Thm_GlobalTheory_SplitLinear_Law_mul
import Theorems.hex_d3.hex_4b.Thm_GlobalTheory_SplitLinear_fac_mul
import Theorems.hex_eb.hex_67.Thm_GlobalTheory_SplitLinear_fac_one
import Theorems.hex_79.hex_92.Thm_GlobalTheory_SplitLinear_law_place
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
import Theorems.hex_78.hex_46.Thm_GlobalTheory_WeilSplit_cut_mul_cut
import Theorems.hex_b1.hex_e3.Thm_GlobalTheory_WeilSplit_ext_mt
import Theorems.hex_29.hex_02.Thm_GlobalTheory_WeilSplit_idem_laws
import Theorems.hex_98.hex_90.Thm_GlobalTheory_WeilSplit_mt_cut_sub
import Theorems.hex_1a.hex_a4.Thm_GlobalTheory_WeilSplit_split_det
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke GlobalTheory.ThetaMove GlobalTheory.VecInv
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {D : D7} {S T : HSp D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
variable {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {a : AE D} {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)}
variable {χS χT : (AE D)ˣ →* Circle}
variable {ψ : AddChar (AF D.host.F) ℂ} {f₀ : WO S T → ℂ}
variable (hW : IsWeilDatumO ψ S T χS χT om) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) (ha : a * a = a)
  (hinf : infPart D a = 0) (hc : a * cA D a = 0) (hf : IsThetaFunO ψ S T f₀)
  (hv : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f₀)
  (hTm : IsPlaceModel ψ (symplO S T) (heisO ψ S T) a (latO S T ΛS ΛT fun _ => True) 1 f₀ Tm)
include hW hS hT ha hinf hc hf hv hTm
theorem solution {ι : Type} (es : ι → AE D) (P : Finset ι) :
    (∀ i ∈ P, IsSplitIdem D (es i)) → (∀ i ∈ P, ∀ j ∈ P, j ≠ i → es i * es j = 0) →
      (∀ i ∈ P, ∀ j ∈ P, es i * cA D (es j) = 0) → (∀ i ∈ P, a * es i = es i) → ∀ (g : GA D S) (h : GA D T),
      SuppAt (∑ i ∈ P, es i) S g → SuppAt (∑ i ∈ P, es i) T h →
      ∀ x y, IsDetAt (∑ i ∈ P, es i) S g x → IsDetAt (∑ i ∈ P, es i) T h y →
        Law om a (latO S T ΛS ΛT fun _ => True) Tm g h (fac S T χS χT x y) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ _ _ g h hg hh x y hx hy
    rw [Finset.sum_empty] at hg hh hx hy
    have k : ∀ (V : HSp D) (g : GA D V), SuppAt 0 V g → g = 1 := fun V g hg => GlobalTheory.WeilSplit.ext_mt (by
      rw [mt_one, ← sub_eq_zero]
      ext i j
      rw [← hg i j, RingHom.map_zero, add_zero, zero_mul, Matrix.zero_apply])
    have k' : ∀ (V : HSp D) (g : GA D V) (x : (AE D)ˣ), IsDetAt 0 V g x → x = 1 := fun V g x hx =>
      Units.ext (hx.trans (by rw [zero_mul, zero_add, sub_zero, Units.val_one]))
    intro Φ _
    rw [k S g hg, k T h hh, k' S g x hx, k' T h y hy, Prod.mk_one_one, map_one, fac_one, one_smul,
      Module.End.one_apply]
    simp only [actO, inv_one, mt_one, Matrix.mul_one, Matrix.one_mul]
  | insert i P hi ih =>
    intro h1 h2 h3 h4 g h hg hh x y hx hy
    have m0 := Finset.mem_insert_self i P
    have h1' : ∀ j ∈ P, IsSplitIdem D (es j) := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have h2' : ∀ j ∈ P, ∀ k ∈ P, k ≠ j → es j * es k = 0 := fun j hj k hk =>
      h2 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have ih' := ih h1' h2' (fun j hj k hk => h3 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      fun j hj => h4 j (Finset.mem_insert_of_mem hj)
    have a0 : (∑ j ∈ P, es j) * ∑ j ∈ P, es j = ∑ j ∈ P, es j :=
      GlobalTheory.PlaceModelSum.IsOrthSum.idem ⟨ι, P, es, h1', h2', rfl⟩
    have a1 : es i * ∑ j ∈ P, es j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => h2 i m0 j (Finset.mem_insert_of_mem hj) fun h => hi (h ▸ hj)
    have a2 : (∑ j ∈ P, es j) * cA D (es i) = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => h3 j (Finset.mem_insert_of_mem hj) i m0
    have a3 : (∑ j ∈ P, es j) * cA D (∑ j ∈ P, es j) = 0 := by
      rw [map_sum, Finset.sum_mul_sum]
      exact Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k hk =>
        h3 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi] at hg hh hx hy
    have he := h1 i m0
    generalize ∑ j ∈ P, es j = e' at *
    obtain ⟨hb, hc₁, hb', hc', d2, d3, d4⟩ :=
      GlobalTheory.WeilSplit.idem_laws (cA D) GlobalTheory.DualPairCheck.cA_cA he.1 he.2.1 a0 a1 a2 a3
    have s1 : ∀ (V : HSp D) (g : GA D V), SuppAt (es i) V (GlobalTheory.WeilSplit.cut _ hb hc₁ V g) := fun V g i j => by
      rw [GlobalTheory.WeilSplit.mt_cut_sub, ← mul_assoc, hb]
    have s2 : ∀ (V : HSp D) (g : GA D V), SuppAt (es i + e') V g → SuppAt e' V (GlobalTheory.WeilSplit.cut _ hb' hc' V g) :=
      fun V g hg i j => by
        rw [GlobalTheory.WeilSplit.mt_cut_sub]
        exact d4 _ (hg i j)
    have r1 := law_place hW hS hT ha hinf hc hf hv hTm he (h4 i m0) (s1 S g) (s1 T h)
    have r2 := ih' _ _ (s2 S g hg) (s2 T h hh) _ _ (isDetAt_detAt e' a0 S _) (isDetAt_detAt e' a0 T _)
    have r3 := r1.mul hS.1 hT.1 r2
    exact r3.congr (GlobalTheory.WeilSplit.cut_mul_cut hb hc₁ hb' hc' S g) (GlobalTheory.WeilSplit.cut_mul_cut hb hc₁ hb' hc' T h)
      ((fac_mul _ _ _ _).symm.trans (congrArg₂ (fac S T χS χT)
        (GlobalTheory.WeilSplit.split_det hb hc₁ he.1 a0 a1 d2 d3 hb' hc' hx).symm
        (GlobalTheory.WeilSplit.split_det hb hc₁ he.1 a0 a1 d2 d3 hb' hc' hy).symm))
