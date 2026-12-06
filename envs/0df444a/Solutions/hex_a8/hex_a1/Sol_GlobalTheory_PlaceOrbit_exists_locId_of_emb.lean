-- Prove2me | solution 1 for GlobalTheory.PlaceOrbit.exists_locId_of_emb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:59:41.354315+00:00
-- url     : https://prove2.me/submissions/b45e7b13-1646-4a49-9830-980a15626d7a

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
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_c9.hex_98.Thm_Formalism_HC_HostRaw_dvd_condN_iff_small
import Theorems.hex_87.hex_0b.Thm_Formalism_L2_G_frob_eq
import Theorems.hex_11.hex_16.Thm_Formalism_L2_G_orderOf_zPsi
import Theorems.hex_64.hex_94.Thm_Formalism_L2_G_posCompat_of_base
import Theorems.hex_08.hex_8e.Thm_GlobalTheory_PlaceOrbit_exists_locId_host
import Theorems.hex_93.hex_c5.Thm_GlobalTheory_PlaceOrbit_liesOver_of_mem
import Theorems.hex_d0.hex_f1.Thm_GlobalTheory_PlaceOrbit_unramified_of_inertia
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.BasicNotions.Examples₂.LevelValuationRings
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField QuadraticAlgebra
variable {R : Ranks} (H : Host R) (p : ℕ)
end Formalism.BasicNotions.Examples₂.LevelValuationRings
end
end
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
theorem solution (D : D7) (u : D.what₂.Word)
    (Lc : ColLevel D.R D.host.F D.host.E D.sp D.host.g (D.mem u).C (D.mem u).A (D.clsLat u)) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    (iK : KfRec D w (frobOrder D (D.what₂.places.resChar w)) →+* ℂ_[(D.what₂.places.resChar w)])
    (lam : (algebraicClosure ℚ ℂ) →+* ℂ_[(D.what₂.places.resChar w)]) :
    ∃ I : LocId Lc (D.what₂.places.resChar w) (nOrb (zH D.R.toFrame (hP D (D.what₂.places.resChar w))))
        (WQ (D.what₂.places.resChar w) (frobOrder D (D.what₂.places.resChar w)))
        (QQ (D.what₂.places.resChar w) (frobOrder D (D.what₂.places.resChar w))),
      ∀ ψ, (pack D u Lc w hg.2.1 (frobOrder_spec D hg).1 (frobOrder_spec D hg).2 I ψ).posOK iK lam := by
  have hn : frobOrder D (D.what₂.places.resChar w) = orderOf (D.R.iota (hP D (D.what₂.places.resChar w))) :=
    orderOf_zPsi _ _
  obtain ⟨h2, hq, hd, -, -⟩ := Formalism.BasicNotions.Examples₂.LevelValuationRings.of_cls D.host _ hg.2.2.1
  have hN : ¬ D.what₂.places.resChar w ∣ D.host.condN := fun hdv =>
    ((D.host.toHostRaw.dvd_condN_iff_small hg.1).1 hdv).elim h2 fun h' => h'.elim hq hd
  have := D.host.hostE_isGalois
  obtain ⟨I, h1, h3⟩ := exists_locId_host (H := D.host) (p := D.what₂.places.resChar w)
    (h := D.R.iota (hP D (D.what₂.places.resChar w)))
    (fun Q hQ => by
      have := liesOver_of_mem Q hQ
      exact unramified_of_inertia _ fun σ hσ => ((D.host.der.frob _ hN Q.asIdeal).2.2.2 σ).1 hσ)
    (fun Q hQ σ hσ => by
      have := liesOver_of_mem Q hQ
      exact ((D.host.gal).symm_apply_eq.2 (frob_eq D hg Q.asIdeal σ hσ).symm).symm)
    (hn ▸ (frobOrder_spec D hg).1) (hn ▸ (frobOrder_spec D hg).2) hn Lc
    (iK.comp ((extRec D w (frobOrder D (D.what₂.places.resChar w))).φK.comp (iota _ _))) lam
  exact ⟨I, fun ψ => posCompat_of_base D.host _ _ _ I.iw iK lam h1 h3⟩
