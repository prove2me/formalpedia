-- Prove2me | solution 1 for GlobalTheory.LowPartFin.atPl_heisOp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:12:19.112038+00:00
-- url     : https://prove2.me/submissions/822ad6b7-b6bb-4102-8e84-304ec1b332cd

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDerivaStatement
import Definitions.hex_44.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFockVacuumLineUniqueOfHeisenbergDerivatiStatement
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_da.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigFirstMatchedRepsCompat
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.LowPartFin
open GlobalTheory.RealLift
variable {F : Type} [Field F] [NumberField F] {P Q R S : ℕ}
namespace GlobalTheory.LowPartFin
theorem _root_.solution (w : InfinitePlace F) (c : Matrix (Formalism.BasicNotions.TH.Ix P Q) (Formalism.BasicNotions.TH.Ix R S) ℂ) :
    atPlL w (heisOp c) ∈ Submodule.span ℂ (Set.range (ladder (F := F) (P := P) (Q := Q) (R := R) (S := S))) := by
  have h : heisOp c ∈ Submodule.span ℂ
      (Set.range fun j : Formalism.BasicNotions.TH.Ln P Q R S × Bool => if j.2 then Formalism.BasicNotions.TH.raiB j.1 else Formalism.BasicNotions.TH.lowB j.1) := by
    unfold heisOp
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => Submodule.sub_mem _ ?_ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, true), rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, false), rfl⟩)
  have h2 := Submodule.mem_map_of_mem (f := atPlL w) h
  rw [Submodule.map_span] at h2
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact ⟨(w, j), rfl⟩
end GlobalTheory.LowPartFin
