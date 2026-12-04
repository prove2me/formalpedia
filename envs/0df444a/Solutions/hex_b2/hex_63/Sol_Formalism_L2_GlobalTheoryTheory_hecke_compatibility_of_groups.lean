-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.hecke_compatibility_of_groups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:48:45.81234+00:00
-- url     : https://prove2.me/submissions/a7690d37-a947-49c6-8eb5-40b873417e75

import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Definitions.hex_61.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GlobalReductionOfCompatibleFamily
import Theorems.hex_44.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_base_lattice_convention_of_flags
import Theorems.hex_06.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_base_lattice_convention_of_hermitian
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.Lnk NumberField
attribute [instance] CurveObj.nf
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} {O : GlobalObjF Fm} {C : ℝ} (hT : GlobalTiesF O) (hC : GlobalClaimsF O C)
    (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word) : IncidenceTransportConditions (Fm.D x i) u := by
  have hs : SeenDef (Fm.D x i) (Formalism.L2.Herm.toErrX (O.T x i).herm) := (hT.extra x hx i).join.errX_eq ▸ (Fm.ex x hx i).err.seen
  have hP := hC.pend x hx i
  exact ⟨hP.UpDownIncidenceInverse u, hP.admT u, base_lattice_convention_of_flags _ hs u (base_lattice_convention_of_hermitian (O.T x i).herm u), hP.br u⟩
end Formalism.L2.GlobalTheoryTheory
