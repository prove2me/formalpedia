-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.latOfLattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:24:18.725896+00:00
-- url     : https://prove2.me/submissions/2b812f5e-dd4d-4886-a3a8-f990833ac511

import Mathlib
import Definitions.hex_a6.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinOrd
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_60.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLatOfLattice
import Theorems.hex_a0.hex_13.Thm_Formalism_L2_SG_PoincareInHH_Cut_LatticeCoordinateLemmas_crd_gv
import Theorems.hex_5a.hex_a0.Thm_Formalism_L2_SG_PoincareInHH_Cut_LatticeCoordinateLemmas_gv_crd
import Theorems.hex_91.hex_51.Thm_P2M_PIW_AdelClassFin_lattice_intersection__c78dcf3d0364
import Theorems.hex_6a.hex_e8.Thm_PIW_AdelClassFin_lattice_denominator
import Theorems.hex_8c.hex_0d.Thm_PIW_AdelClassFin_mLat_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.Pf
open Matrix NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open LatticeCoordinateLemmas
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution {D : D7} (X : HidaSetting D) (u : D.what₂.Word) : LatOfLattice X u := by
  intro h
  haveI : RingHomSurjective (sO' X) := ⟨(RingOfIntegers.mapRingEquiv X.ιE).surjective⟩
  haveI : RingHomSurjective (sE X) := ⟨X.ιE.surjective⟩
  obtain ⟨hfg, hspan⟩ := PIW.AdelClassFin.mLat_of PIW.AdelClassFin.lattice_intersection'
    PIW.AdelClassFin.lattice_denominator X.B.I ((h : X.B.I.Gf) * X.xu u)
  refine ⟨(PIW.AdelClassFin.abelian₂ X.B.I ((h : X.B.I.Gf) * X.xu u)).map (gvO X), ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      show X.B.I.fmat ((h : X.B.I.Gf) * X.xu u)⁻¹ *ᵥ incl X.B.I (X.crd (gv X v)) ∈ X.B.I.Lf
      rw [crd_gv]
      exact hv
    · intro hy
      exact ⟨X.crd y, hy, gv_crd X y⟩
  · refine ⟨hfg.map _, ?_⟩
    rw [Submodule.map_coe, show ⇑(gvO X) = ⇑(gvE X) from rfl, Submodule.span_image, hspan,
      Submodule.map_top, LinearMap.range_eq_top]
    exact fun y => ⟨X.crd y, gv_crd X y⟩
end Formalism.L2.SG.PoincareInHH.Cut
