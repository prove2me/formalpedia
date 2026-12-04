-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.BwLat.ite_atInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:22:08.109433+00:00
-- url     : https://prove2.me/submissions/b169b246-555e-42f1-ab1a-a5ec761acf02

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr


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
theorem _root_.solution {p : Prop} (d d' : Decidable p) {e e' : ι → E →+* ℂ} (h : e = e') (A B : Matrix (Fin n) (Fin n) E) (τ : ι) :
    @ite _ p d (atInf e A τ) (atInf e B τ) = @ite _ p d' (atInf e' A τ) (atInf e' B τ) := by
  subst h
  congr
end GlobalTheory.Mem.Col2.BwLat
