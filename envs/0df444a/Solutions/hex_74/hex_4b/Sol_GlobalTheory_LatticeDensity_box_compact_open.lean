-- Prove2me | solution 1 for GlobalTheory.LatticeDensity.box_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:56:01.088265+00:00
-- url     : https://prove2.me/submissions/03088172-03ce-440a-ade0-22e021bb69fe

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_80.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsScaling
import Definitions.hex_8c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualRealMulRealDualEqOne
import Definitions.hex_85.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsResidueEqZeroIff
import Definitions.hex_68.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasureRealValuedLeExp
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FibreMassConstOfNormEqOne
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardSumBinaryFormNeZero
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqIdOfIsUnramifiedAt
import Definitions.hex_b4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldIffNoResidualRoot
import Definitions.hex_27.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalDensityOfSelfDualLatticeLemmas
import Theorems.hex_db.hex_96.Thm_GlobalTheory_LatticeDensity_ball_compact_open

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.LatticeDensity
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SelfDualLatticeCompare
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {V : Type} [AddCommGroup V] [Module (Fv F v) V] [TopologicalSpace V]
  {ι : Type} [Fintype ι] (e : V ≃L[Fv F v] (ι → Fv F v))
namespace GlobalTheory.LatticeDensity
theorem _root_.solution (m : ℤ) : IsCompact (box v e m : Set V) ∧ IsOpen (box v e m : Set V) := by
  have h : (box v e m : Set V) = e.toHomeomorph ⁻¹'
      Set.pi Set.univ fun _ => {x : Fv F v | Valued.v x ≤ WithZero.exp m} := by
    ext x
    exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
  rw [h]
  exact ⟨(Homeomorph.isCompact_preimage _).2 (isCompact_univ_pi fun _ => (ball_compact_open v m).1),
    (Homeomorph.isOpen_preimage _).2
      (isOpen_set_pi Set.finite_univ fun _ _ => (ball_compact_open v m).2)⟩
end GlobalTheory.LatticeDensity
