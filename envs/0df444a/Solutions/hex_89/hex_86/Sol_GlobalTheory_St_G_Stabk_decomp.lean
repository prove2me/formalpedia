-- Prove2me | solution 1 for GlobalTheory.St.G.Stabk.decomp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:53:25.676281+00:00
-- url     : https://prove2.me/submissions/aedf7aba-e863-4516-ac12-7dcbfe5c3aa4

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_78.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinkUnique
import Definitions.hex_05.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGram
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFacts
import Definitions.hex_d2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MiddleLatticeSelfDualAnisotropicPairingStatement
import Definitions.hex_63.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedColumnLatticeHasLevelAndDualGeneratorStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLattice
import Theorems.hex_27.hex_2f.Thm_GlobalTheory_St_G_Stabk_mem_span_q
import Theorems.hex_42.hex_0f.Thm_GlobalTheory_T_middleLattice_selfDual_anisotropic_pairing
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Stabk
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
theorem solution (hw : WittX X u wt) {x₀ : (VS D).V} (hx₀ : x₀ ∈ X.Lb) (h1 : (VS D).hT (X.zu u) x₀ = 1)
    {y : (VS D).V} (hy : y ∈ (VS D).L0) :
    ∃ (c c' : Fin D.R.rS → D.host.E) (s : X.B.I.E) (w : Fin (D.R.N 0) → D.host.E),
      s ∈ (algebraMap (𝓞 X.B.I.E) X.B.I.E).range ∧ w ∈ Mq wt ∧
      y = ∑ a, c a • X.eX a + ∑ a, c' a • X.fY a + X.ιE s • x₀ + ∑ j, w j • qFr wt j := by
  obtain ⟨-, -, hsplit⟩ := GlobalTheory.T.middleLattice_selfDual_anisotropic_pairing D X u
  have hLb_L0 : X.Lb ≤ (VS D).L0 := by
    rw [X.Lam_split]
    exact le_sup_right.trans le_sup_left
  have hint : ∀ a ∈ (VS D).L0, ∀ b ∈ (VS D).L0,
      (VS D).hT a b ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
    intro a ha b hb
    have hu := (VS D).baseLattice_isUnimodular
    unfold Formalism.HermitianLatticesTheory.IsUnimodular at hu
    have hb' : b ∈ Formalism.HermitianLatticesTheory.dual (VS D).hT (VS D).L0 := by rw [hu]; exact hb
    unfold Formalism.HermitianLatticesTheory.dual Formalism.E.hdual at hb'
    simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.restrictScalars_apply] at hb'
    obtain ⟨o, ho⟩ := Submodule.mem_one.1 (hb' a ha)
    exact ⟨o, ho⟩
  have hy'Lb := hsplit y hy
  generalize hY : y - ∑ a, (VS D).hT (X.fY a) y • X.eX a - ∑ a, (VS D).hT (X.eX a) y • X.fY a = y' at hy'Lb
  obtain ⟨o, ho⟩ := hint _ (hLb_L0 (X.zu_Lb u)) _ (hLb_L0 hy'Lb)
  have hperp : ∀ a, (VS D).hT (X.eX a) (y' - (VS D).hT (X.zu u) y' • x₀) = 0 := by
    intro a
    rw [map_sub, map_smul, (X.Lb_perp _ hy'Lb a).1, (X.Lb_perp _ hx₀ a).1, smul_zero, sub_zero]
  have hperp' : ∀ a, (VS D).hT (X.fY a) (y' - (VS D).hT (X.zu u) y' • x₀) = 0 := by
    intro a
    rw [map_sub, map_smul, (X.Lb_perp _ hy'Lb a).2, (X.Lb_perp _ hx₀ a).2, smul_zero, sub_zero]
  have hzp : (VS D).hT (X.zu u) (y' - (VS D).hT (X.zu u) y' • x₀) = 0 := by
    rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]
  obtain ⟨w, hw'⟩ := mem_span_q X u wt hw _ hperp hperp' hzp
  have hs : (VS D).hT (X.zu u) y' • x₀ ∈ X.Lb := by
    rw [← ho, algebraMap_smul]
    exact X.Lb.smul_mem o hx₀
  refine ⟨fun a => (VS D).hT (X.fY a) y, fun a => (VS D).hT (X.eX a) y,
    X.ιE.symm ((VS D).hT (X.zu u) y'), w, ?_, ?_, ?_⟩
  · refine ⟨NumberField.RingOfIntegers.mapRingEquiv X.ιE.symm o, ?_⟩
    rw [← ho]
    rfl
  · unfold Mq
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, Fintype.linearCombination_apply, ← hw']
    exact hLb_L0 (X.Lb.sub_mem hy'Lb hs)
  · rw [RingEquiv.apply_symm_apply, ← hw', ← hY]
    abel
