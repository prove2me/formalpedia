-- Prove2me | solution 1 for GlobalTheory.HeckeRowsCompare.suppF_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:24:36.884759+00:00
-- url     : https://prove2.me/submissions/420fca53-8223-4be0-90fc-e3c97f11ac2c

import Mathlib
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertLocalIndices
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
import Theorems.hex_1d.hex_5f.Thm_GlobalTheory_HeckeRowsCompare_idem_mul_eq
import Theorems.hex_3b.hex_fa.Thm_GlobalTheory_HeckeRowsCompare_map_eq_one_iff
import Theorems.hex_39.hex_ab.Thm_GlobalTheory_HeckeRowsCompare_mem_locGrp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
theorem solution {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (hε : IsPlaceIdem D v ε) {g : GA D V}
    (hg : g ∈ GfC V) : SuppF V (algebraMap _ _ ε) g ↔ fin V g ∈ locGrp V v := by
  have key : ∀ v', (Units.val (finHom V g)).map (cmp D v') = (Formalism.L2.Theta.mt V g).map ((cmp D v').comp (finPart D)) :=
    fun _ => rfl
  rw [mem_locGrp]
  constructor
  · intro h v' hv
    refine (key v').trans ((GlobalTheory.HeckeRowsCompare.map_eq_one_iff _ _).2 fun i j => ?_)
    obtain ⟨α, rfl, -, a0⟩ := hε
    have h2 : (cmp D v').comp (finPart D) (algebraMap _ (Formalism.L2.Theta.AE D) (pairA D.host.F 0 α)) = 0 := by
      change evalV D.host.F v' α ⊗ₜ[D.host.F] (1 : D.host.E) = 0
      rw [a0 v' hv, TensorProduct.zero_tmul]
    rw [← h i j, RingHom.map_mul, h2, zero_mul]
  · intro h i j
    have h0 : (Formalism.L2.Theta.mt V g).map (infPart D) = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hg)
    exact idem_mul_eq hε _ ((GlobalTheory.HeckeRowsCompare.map_eq_one_iff _ _).1 h0 i j)
      fun v' hv => (GlobalTheory.HeckeRowsCompare.map_eq_one_iff _ _).1 ((key v').symm.trans (h v' hv)) i j
