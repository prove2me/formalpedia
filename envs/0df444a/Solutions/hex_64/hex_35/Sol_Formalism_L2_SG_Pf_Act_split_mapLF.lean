-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.split_mapLF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:41:35.697942+00:00
-- url     : https://prove2.me/submissions/fa9002c6-e99c-47ba-9a88-8acfca65af87

import Mathlib
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_71.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActFrame
import Definitions.hex_a2.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Theorems.hex_ca.hex_f1.Thm_Formalism_L2_SG_Pf_Act_latSpan_gmap
import Theorems.hex_73.hex_15.Thm_Formalism_L2_SG_Pf_Act_e_mapLF
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermOp Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution (Y : Full X) {u' : D.what₂.Word} {Λ' : Submodule (𝓞 D.host.E) (VS D).V} (hΛ' : Λ' ∈ Y.what₂ u')
    {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) :
    ∃ (f : Fin D.R.rS → (VS D).V) (L : Submodule (𝓞 D.host.E) (VS D).V),
      (∀ a b, (VS D).hT (f a) (f b) = 0) ∧
      (∀ a b, (VS D).hT ((mapLF γ (lf D (X.Fu u'))).fl.e a) (f b) = if a = b then 1 else 0) ∧
      (∀ x ∈ L, ∀ a, (VS D).hT ((mapLF γ (lf D (X.Fu u'))).fl.e a) x = 0 ∧ (VS D).hT (f a) x = 0) ∧
      Formalism.HermitianLatticesTheory.gmap γ Λ' = latSpan (aaS D) (mapLF γ (lf D (X.Fu u'))).fl.e ⊔ L ⊔
        latSpan (fun a => (aaS D a)⁻¹) f := by
  obtain ⟨f, L, hff, hef, hLp, -, hΛ⟩ := Y.split u' Λ' hΛ'
  have he : (mapLF γ (lf D (X.Fu u'))).fl.e = fun a => γ ((X.Fu u').e a) := funext (e_mapLF hγ _)
  refine ⟨fun a => γ (f a), Formalism.HermitianLatticesTheory.gmap γ L, fun a b => (hγ (f a) (f b)).trans (hff a b),
    fun a b => ?_, fun x hx a => ?_, ?_⟩
  · rw [he]
    exact (hγ _ _).trans (hef a b)
  · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    rw [he]
    exact ⟨(hγ _ _).trans (hLp y hy a).1, (hγ _ _).trans (hLp y hy a).2⟩
  · have hsup : ∀ A B : Submodule (𝓞 D.host.E) (VS D).V,
        Formalism.HermitianLatticesTheory.gmap γ (A ⊔ B) = Formalism.HermitianLatticesTheory.gmap γ A ⊔ Formalism.HermitianLatticesTheory.gmap γ B :=
      fun A B => Submodule.map_sup _ _ _
    rw [he, hΛ, hsup, hsup, latSpan_gmap, latSpan_gmap]
end Formalism.L2.SG.Pf.Act
