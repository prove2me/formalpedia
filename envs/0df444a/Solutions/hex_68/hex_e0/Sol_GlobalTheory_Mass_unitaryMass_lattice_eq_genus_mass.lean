-- Prove2me | solution 1 for GlobalTheory.Mass.unitaryMass_lattice_eq_genus_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:45:42.440236+00:00
-- url     : https://prove2.me/submissions/aec52cc4-0c1c-45c1-92f9-e0f518a727d6

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryMassLatticeEqGenusMass
import Theorems.hex_05.hex_84.Thm_GlobalTheory_Mass_classMass_lattice_eq_genus_mass
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_71.hex_22.Thm_GlobalTheory_Mass_unitaryMass_comap_swapPts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.UG.CS
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.Mass
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (hσ : IsCMExt F E σ) (hJ : IsHermND σ J)
    (hd : IsTotDef σ J) (hs : ∀ e, (σ : E →+* E) ((σ : E →+* E) e) = e) (Λ : Submodule (𝓞 E) (Fin M → E))
    (hΛ : Module.Finite (𝓞 E) Λ) (hsp : Submodule.span E (Λ : Set (Fin M → E)) = ⊤) :
    letI := starOfInv (σ : E →+* E) hs
    GlobalTheory.Mass.unitaryMass σ J (((levelAfL σ J Λ).subgroupOf (UPts σ J (Af F))).comap
                 (GlobalTheory.Mass.swapPts (Af F) σ J : HA (Af F) σ J →* UPts σ J (Af F))) =
      Formalism.HermitianLatticesTheory.mass (formJ (σ : E →+* E) hs J 1) Λ :=
  (GlobalTheory.Mass.unitaryMass_comap_swapPts σ J _).trans (GlobalTheory.Mass.classMass_lattice_eq_genus_mass hσ hJ hd hs Λ hΛ hsp)
end GlobalTheory.Mass
