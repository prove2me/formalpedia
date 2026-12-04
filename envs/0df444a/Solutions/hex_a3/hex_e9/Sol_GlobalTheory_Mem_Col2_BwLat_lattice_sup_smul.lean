-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.BwLat.lattice_sup_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:22:09.71368+00:00
-- url     : https://prove2.me/submissions/075e11ad-8f65-457e-abfe-d06f161e0fb0

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Theorems.hex_6a.hex_26.Thm_Formalism_L2_Col_Deco_Ok_L_lattice
import Theorems.hex_71.hex_81.Thm_Formalism_L2_Col_Deco_Ok_L_le_Lsh
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.BwLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.LvT.Built.ValLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
variable {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2.BwLat
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (I : Ideal (𝓞 E)) :
    Submodule.IsLattice E (d.L ⊔ I • d.Lsh : Submodule (𝓞 E) (Sp E n)) :=
  lattice_between hd.L_lattice hd.Lsh_lattice le_sup_left (sup_le hd.L_le_Lsh Submodule.smul_le_right)
end GlobalTheory.Mem.Col2.BwLat
