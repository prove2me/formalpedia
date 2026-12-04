-- Prove2me | solution 1 for GlobalTheory.FunObjModel.liftA_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:42:11.348716+00:00
-- url     : https://prove2.me/submissions/94380247-599a-4035-8015-06ba7df8137e

import Mathlib
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_d5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuotVolumeNeZeroNeTop
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_bd.hex_43.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsOmegaLeb
import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_19.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBplusNeZero
import Theorems.hex_03.hex_b2.Thm_GlobalTheory_FunObjModel_isAt_unique
import Theorems.hex_3d.hex_81.Thm_GlobalTheory_FunObj_Vol_IsAt_haar_fund
import Theorems.hex_de.hex_7a.Thm_GlobalTheory_FunObj_liftA_apply
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory GlobalTheory.FunObjModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil)
namespace GlobalTheory.FunObjModel
theorem _root_.solution {M M' : Vol G} (a : Arrow T) {K} (h : M.IsAt a.src K) (h' : M'.IsAt a.src K) (f : Sch G a) (F : Fn G a.src)
    (hinv : ∀ x, ∀ γ ∈ GQ (G.V a.src), ∀ g, W.kerA a f (γ * g) x * F (γ * g) = W.kerA a f g x * F g) :
    liftA W M a f F = liftA W M' a f F := by
  obtain ⟨hloc, hsc, ht2, hbor, htg, hdisc, hcount⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D (G.V a.src)
  have hν : M.ν a.src = M'.ν a.src := isAt_unique h h'
  obtain ⟨hH, hfd⟩ := h.haar_fund
  obtain ⟨-, hfd'⟩ := h'.haar_fund
  rw [← hν] at hfd'
  funext x
  rw [liftA_apply, liftA_apply, ← hν]
  exact hfd.setIntegral_eq hfd' fun γ y => hinv x γ γ.2 y
end GlobalTheory.FunObjModel
