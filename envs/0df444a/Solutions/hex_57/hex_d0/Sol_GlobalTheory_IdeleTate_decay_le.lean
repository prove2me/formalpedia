-- Prove2me | solution 1 for GlobalTheory.IdeleTate.decay_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:08:25.475652+00:00
-- url     : https://prove2.me/submissions/4fcbc5fd-49b3-4844-8b6d-3deb5c930708

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_e6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayMeasurableStatement
import Definitions.hex_df.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerIsOpenStatement
import Definitions.hex_40.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerAbsFiniteEqOneStatement
import Definitions.hex_7e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecaySizeArchimedeanUnitInvariantStatement
import Definitions.hex_95.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummableStatement
import Definitions.hex_87.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerDecayIntegralFiniteStatement
import Definitions.hex_98.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayIntegrable
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_6d.hex_96.Thm_GlobalTheory_IdeleDecay_size_nonneg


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleTate
open GlobalTheory.IdeleDecay
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.modTop
attribute [local instance] GlobalTheory.IdeleTate.borelIdeleT
namespace GlobalTheory.IdeleTate
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N m : ℕ)
    (l : (AE F E)ˣ) : decay F E N m l ≤ ((1 + size F E l.1) ^ N)⁻¹ := by
  unfold decay
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one (size_nonneg _)) _)
end GlobalTheory.IdeleTate
