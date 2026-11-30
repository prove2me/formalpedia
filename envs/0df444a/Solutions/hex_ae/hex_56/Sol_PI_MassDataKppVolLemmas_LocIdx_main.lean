-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.LocIdx_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:15:23.237795+00:00
-- url     : https://prove2.me/submissions/34fe4ec6-d91b-4ba0-ac7f-538eb22eb97d

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Definitions.hex_9d.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
import Definitions.hex_09.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_HaarIdx
import Definitions.hex_04.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdx
import Theorems.hex_04.hex_6c.Thm_PI_MassDataKppVolLemmas_LocIdx_A_le
import Theorems.hex_6d.hex_3d.Thm_PI_MassDataKppVolLemmas_LocIdx_g_ne
import Theorems.hex_98.hex_d3.Thm_PI_MassDataKppVolLemmas_LocIdx_Kg_sub
import Theorems.hex_42.hex_f3.Thm_MassDataIdxK_stK_gen
import Theorems.hex_d2.hex_56.Thm_MassDataIdxSteps_stK_holds
import Theorems.hex_d3.hex_00.Thm_MassDataIdxSteps_stTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology
open scoped ENNReal TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized) (p : TypX X) :
    ∃ K : Subgroup (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J),
      (K : Set (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J)) = Kv X.B.I.cm.sig X.B.I.J (lamS X) p.1 ∧
      IsCompact (K : Set (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J)) ∧ LocIdx_Asub X hb hK p ≤ K ∧
      IsOpen (LocIdx_Asub X hb hK p : Set (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J)) ∧
      (LocIdx_Asub X hb hK p).relIndex K ≠ 0 := by
  obtain ⟨K, hKeq, -, hKc, -⟩ := MassDataIdxSteps.stK_holds X p
  have := (MassDataIdxSteps.stTop X p).1
  have hle : LocIdx_Asub X hb hK p ≤ K := by
    intro y hy
    have hy' := LocIdx_A_le X hb hK hL p y hy
    show y ∈ (K : Set (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J))
    rw [hKeq]
    exact hy'
  obtain ⟨-, -, -, -, hgo⟩ := MassDataIdxK.stK_gen p.1 X.B.I.cm.sig X.B.I.J X.B.I.L X.B.I.L_span X.B.I.L_fg X.B.g
    (LocIdx_g_ne X)
  have h1 : (1 : HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J) ∈
      Kgv X.B.I.cm.sig X.B.I.J (lamS X) X.B.g p.1 := by
    refine ⟨?_, fun y _ => ⟨0, Submodule.zero_mem _, ?_⟩⟩
    · have h1K := K.one_mem
      rw [← SetLike.mem_coe, hKeq] at h1K
      exact h1K
    · rw [smul_zero]
      show Matrix.mulVec ((1 : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) - 1) y = 0
      rw [sub_self, Matrix.zero_mulVec]
  have hAo : IsOpen (LocIdx_Asub X hb hK p : Set (HA (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J)) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1)
      (Filter.mem_of_superset (hgo.mem_nhds h1) (LocIdx_Kg_sub X hb hK hL p))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hUo : IsOpen (((LocIdx_Asub X hb hK p).subgroupOf K : Subgroup K) : Set K) := by
    rw [Subgroup.coe_subgroupOf]
    exact hAo.preimage continuous_subtype_val
  have hK1 : ContinuousMul K :=
    ⟨(continuous_mul.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _⟩
  have hK2 : SeparatelyContinuousMul K := inferInstance
  have := Subgroup.quotient_finite_of_isOpen ((LocIdx_Asub X hb hK p).subgroupOf K) hUo
  exact ⟨K, hKeq, hKc, hle, hAo, Subgroup.index_ne_zero_of_finite⟩
end PI.MassDataKppVolLemmas
