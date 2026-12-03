-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.Len.locLen_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:29:13.378677+00:00
-- url     : https://prove2.me/submissions/5851547b-4540-43f8-951e-d1501169dee7

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_78.hex_bc.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_locLen_exact
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.HN Formalism.LFunctionChainParameters Formalism.HN.DualPolygon
open Formalism.L2.GlobalTheoryTheory.FamRec.Len
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
namespace Formalism.L2.GlobalTheoryTheory.FamRec.Len
theorem _root_.solution (w : Ideal R) [w.IsPrime] (A B C : Submodule R V) (hCB : C ≤ B) (hBA : B ≤ A) :
    slopeLatticeData.locLen w (A ⧸ C.comap A.subtype) =
      slopeLatticeData.locLen w (B ⧸ C.comap B.subtype) + slopeLatticeData.locLen w (A ⧸ B.comap A.subtype) := by
  let f : (B ⧸ C.comap B.subtype) →ₗ[R] (A ⧸ C.comap A.subtype) :=
    Submodule.mapQ _ _ (Submodule.inclusion hBA) (fun x hx => hx)
  let g : (A ⧸ C.comap A.subtype) →ₗ[R] (A ⧸ B.comap A.subtype) :=
    Submodule.mapQ _ _ LinearMap.id (fun x hx => hCB hx)
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
    intro h
    have h1 : (Submodule.inclusion hBA b) ∈ C.comap A.subtype := by
      have : Submodule.Quotient.mk (p := C.comap A.subtype) (Submodule.inclusion hBA b) = 0 := h
      exact (Submodule.Quotient.mk_eq_zero _).1 this
    exact (Submodule.Quotient.mk_eq_zero _).2 h1
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.Quotient.mk a, rfl⟩
  have H : Function.Exact f g := by
    intro y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
    constructor
    · intro h
      have h1 : a ∈ B.comap A.subtype := by
        have : Submodule.Quotient.mk (p := B.comap A.subtype) a = 0 := h
        exact (Submodule.Quotient.mk_eq_zero _).1 this
      exact ⟨Submodule.Quotient.mk ⟨a.1, h1⟩, rfl⟩
    · rintro ⟨x, hx⟩
      obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ x
      rw [← hx]
      have : Submodule.Quotient.mk (p := B.comap A.subtype) (Submodule.inclusion hBA b) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 b.2
      exact this
  exact slopeLatticeData.locLen_exact w f g hf hg H
end Formalism.L2.GlobalTheoryTheory.FamRec.Len
