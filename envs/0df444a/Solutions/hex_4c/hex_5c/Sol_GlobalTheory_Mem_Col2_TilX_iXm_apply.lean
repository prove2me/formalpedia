-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TilX.iXm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:02:53.985068+00:00
-- url     : https://prove2.me/submissions/7f208f24-1928-469e-8c3d-13bdd8953ecd

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
theorem _root_.solution {D : D7} (hiX : ∀ x j, iXc D x j = if h : j.1 < D.R.N D.R.m - 1 then x ⟨j.1, h⟩ else 0)
    (hN : D.R.N D.R.m = (D.R.N D.R.m - 1) + 1) (b : Fin (D.R.N D.R.m)) (j : Fin (D.R.N D.R.m - 1)) :
    iXm D b j = if b = Br.iC hN j then 1 else 0 := by
  have e : iXm D b j = iXc D (Pi.single j 1) b := by
    unfold iXm
    rw [LinearMap.toMatrix'_apply]
  rw [e, hiX]
  split_ifs with h1 h2 h2
  · subst h2
    have : (⟨(Br.iC hN j).1, h1⟩ : Fin (D.R.N D.R.m - 1)) = j := Fin.ext rfl
    rw [this, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne]
    intro e2
    have e3 : b.1 = j.1 := congrArg Fin.val e2
    exact h2 (Fin.ext e3)
  · exact absurd (by rw [h2]; exact j.2) h1
  · rfl
end GlobalTheory.Mem.Col2.TilX
