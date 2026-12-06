-- Prove2me | solution 1 for GlobalTheory.DefiniteVolume.covol_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:01:07.338075+00:00
-- url     : https://prove2.me/submissions/677388c4-0a58-427a-87ff-b282a7f28595

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_10.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGaugeVolumeLeClassNumberDefinite
import Theorems.hex_42.hex_19.Thm_GlobalTheory_DefiniteVolume_coset_of_isom
import Theorems.hex_4d.hex_93.Thm_GlobalTheory_DefiniteVolume_isom_equivalence
import Theorems.hex_27.hex_8a.Thm_GlobalTheory_adelicStab_isCompact_isOpen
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.DefiniteVolume
variable (I : AutInst)
theorem solution {r : ℕ} (h : HasSig I r 0) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure]
    [Fintype (Quot (Isom I.E I.n))] :
    covol I.GFset (I.muA μf) Set.univ ≤
      (∏ v, Formalism.REAL.muG (I.ε v) Set.univ) * (Fintype.card (Quot (Isom I.E I.n)) * μf I.Kset) := by
  classical
  let pt : Quot (Isom I.E I.n) → I.GA := fun q =>
    if hq : ∃ x, Quot.mk (Isom I.E I.n) (latOf I h x) = q then hq.choose else 1
  let D : Quot (Isom I.E I.n) → Set I.GA := fun q =>
    Set.univ ×ˢ ((fun g => (pt q).2⁻¹ * g) ⁻¹' I.Kset)
  have hKo : IsOpen I.Kset := (GlobalTheory.adelicStab_isCompact_isOpen I).2.1
  have hDm : ∀ q, MeasurableSet (D q) := fun q =>
    MeasurableSet.univ.prod (hKo.preimage (continuous_const.mul continuous_id)).measurableSet
  have hcover : ∀ z ∈ (Set.univ : Set I.GA), ∃ γ ∈ I.GFset, γ * z ∈ ⋃ q, D q := by
    intro z _
    have hq : ∃ x, Quot.mk (Isom I.E I.n) (latOf I h x) = Quot.mk (Isom I.E I.n) (latOf I h z) :=
      ⟨z, rfl⟩
    have hpt : pt (Quot.mk (Isom I.E I.n) (latOf I h z)) = hq.choose := dif_pos hq
    have e : Isom I.E I.n (latOf I h z) (latOf I h hq.choose) :=
      (isom_equivalence I.E I.n).symm
        ((Equivalence.eqvGen_iff (isom_equivalence I.E I.n)).1 (Quot.eqvGen_exact hq.choose_spec))
    obtain ⟨a, ha, hk⟩ := coset_of_isom I h hq.choose z e
    refine ⟨a, ha, Set.mem_iUnion.2 ⟨Quot.mk (Isom I.E I.n) (latOf I h z), Set.mem_univ _, ?_⟩⟩
    show (pt (Quot.mk (Isom I.E I.n) (latOf I h z))).2⁻¹ * (a * z).2 ∈ I.Kset
    rw [hpt]
    exact hk
  calc covol I.GFset (I.muA μf) Set.univ ≤ I.muA μf (⋃ q, D q) := by
        unfold covol
        exact iInf_le_of_le _ (iInf_le_of_le (MeasurableSet.iUnion hDm) (iInf_le_of_le hcover le_rfl))
    _ ≤ ∑ q, I.muA μf (D q) := measure_iUnion_fintype_le _ _
    _ = ∑ _q : Quot (Isom I.E I.n), (∏ v, Formalism.REAL.muG (I.ε v) Set.univ) * μf I.Kset := by
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [D, AutInst.muA]
        rw [Measure.prod_prod, Measure.pi_univ, measure_preimage_mul]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
