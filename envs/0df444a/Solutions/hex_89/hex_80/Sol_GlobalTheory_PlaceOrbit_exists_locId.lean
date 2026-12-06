-- Prove2me | solution 1 for GlobalTheory.PlaceOrbit.exists_locId
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:44:55.359689+00:00
-- url     : https://prove2.me/submissions/1a868d37-2af5-4d72-b639-d5e81e80f974

import Mathlib
import Definitions.hex_2a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamV
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompletionEquiv
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Theorems.hex_6c.hex_05.Thm_Formalism_BasicNotions_not_dvd_conductor_of_inert
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_13.hex_97.Thm_GlobalTheory_PadicPlaceExt_exists_lam
import Theorems.hex_1a.hex_cc.Thm_GlobalTheory_PlaceOrbit_exists_emb_norm
import Theorems.hex_a8.hex_a1.Thm_GlobalTheory_PlaceOrbit_exists_locId_of_emb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField
namespace GlobalTheory.Mem.LocalPack
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
end GlobalTheory.Mem.LocalPack
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.G GlobalTheory.GO.PlWitt
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceOrbit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem.LocalPack Formalism.MainNotions Formalism.MainNotions.G
attribute [local instance] Formalism.BasicNotions.factResChar
theorem solution : ∀ (D : D7) (u : D.what₂.Word)
    (Lc : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u)) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    ∃ (I : LocId Lc (D.what₂.places.resChar w) (nOrb (zH D.R.toFrame (hP D (D.what₂.places.resChar w))))
        (WQ (D.what₂.places.resChar w) (frobOrder D (D.what₂.places.resChar w)))
        (QQ (D.what₂.places.resChar w) (frobOrder D (D.what₂.places.resChar w))))
      (iK : KfRec D w (frobOrder D (D.what₂.places.resChar w)) →+* ℂ_[(D.what₂.places.resChar w)])
      (lam : (algebraicClosure ℚ ℂ) →+* ℂ_[(D.what₂.places.resChar w)]),
      (∀ z : D.what₂.LL, iK (embRec D w (frobOrder D (D.what₂.places.resChar w)) z) = lamV lam (D.what₂.embLL z)) ∧
      ∀ ψ, (pack D u Lc w hg.2.1 (frobOrder_spec D hg).1 (frobOrder_spec D hg).2 I ψ).posOK iK lam := by
  intro D u Lc w hg
  obtain ⟨iK, -⟩ := exists_emb_norm D w (frobOrder D (D.what₂.places.resChar w))
  obtain ⟨lam, hlam⟩ := GlobalTheory.PadicPlaceExt.exists_lam D.what₂.embLL (iK.comp (embRec D w _))
  obtain ⟨I, hI⟩ := exists_locId_of_emb D u Lc w hg iK lam
  exact ⟨I, iK, lam, hlam, hI⟩
