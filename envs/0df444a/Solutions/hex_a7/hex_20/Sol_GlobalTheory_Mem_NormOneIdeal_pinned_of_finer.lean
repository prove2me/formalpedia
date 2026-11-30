-- Prove2me | solution 1 for GlobalTheory.Mem.NormOneIdeal.pinned_of_finer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:13:28.937099+00:00
-- url     : https://prove2.me/submissions/9250222f-2143-4832-920d-96201e08fbf8

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_b0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubSelfDual
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanValuationLe
import Definitions.hex_e0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
import Theorems.hex_37.hex_51.Thm_GlobalTheory_Mem_NormOneIdeal_pinned_of_equiv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_48.hex_c5.Thm_GlobalTheory_Mem_Col2_toDtTMod_relDetQ
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_Mem_Col2_toDtT_e1Q


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.DetOrd WithZero
open scoped nonZeroDivisors TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NormOneIdeal
open Formalism.MainNotions.TaylorLogMetric Formalism.L2.Herm Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem.Col2
namespace GlobalTheory.Mem.NormOneIdeal
theorem _root_.solution (D : D7) (SQ : Finset (HeightOneSpectrum (𝓞 D.host.E))) (ε : DtQ D.host SQ ≃* D.Dt)
    (hU : D.UO = (UOQ D.host SQ).map ε.toMonoidHom) (h1 : ∀ z, D.e1Dt z = ε (e1Q D.host SQ z))
    (h2 : ∀ (N : ℕ) (L L' : SDLat D.host.E N) (t : DtQ D.host SQ), relDetQ D.host SQ N L.1 L'.1 = QuotientGroup.mk t →
      D.relDet N L L' = QuotientGroup.mk (ε t)) : ∃ idl : D.Dt ⧸ D.UO → IdE D, RelDetPinned D idl := by
  let e : DtQ D.host SQ ⧸ UOQ D.host SQ ≃* D.Dt ⧸ D.UO := QuotientGroup.congr _ _ ε hU.symm
  have he : ∀ t, e (QuotientGroup.mk t) = QuotientGroup.mk (ε t) := fun _ => rfl
  have hm : ∀ t, (modEquiv D.host SQ).symm (toDtTMod D.host SQ t) = t := (modEquiv D.host SQ).symm_apply_apply
  refine ⟨_, pinned_of_equiv D ((modEquiv D.host SQ).symm.trans e) (fun z => ?_) fun N L L' => ?_⟩
  · rw [MulEquiv.trans_apply, ← toDtT_e1Q D.host SQ z, ← toDtTMod_mk, hm, he, h1]
  · obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (relDetQ D.host SQ N L.1 L'.1)
    rw [MulEquiv.trans_apply, ← toDtTMod_relDetQ D.host SQ, hm, h2 N L L' t ht.symm, ← ht, he]
end GlobalTheory.Mem.NormOneIdeal
