-- Prove2me | solution 1 for GlobalTheory.PointLattice.lamX_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:59:52.661515+00:00
-- url     : https://prove2.me/submissions/3ddef52f-a7c5-4c30-83a9-92d16840f44f

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Theorems.hex_6c.hex_ee.Thm_GlobalTheory_PointLattice_globLat_selfDual
import Theorems.hex_cb.hex_77.Thm_GlobalTheory_PointLattice_lamX_eq_globLat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_30.hex_4d.Thm_Formalism_UG_P_adelstab_mem_iff
import Theorems.hex_93.hex_4e.Thm_Formalism_UG_P_csGlob_eq
import Theorems.hex_48.hex_06.Thm_Formalism_UG_P_csGlob_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PointLattice
namespace GlobalTheory.PointLattice
theorem _root_.solution : ∀ (I : AutInst) (x : I.GA), (∀ y, y ∈ lamX I x ↔ I.fmat x.2⁻¹ *ᵥ (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (y i)) ∈ I.Lf) ∧ (lamX I x).FG ∧ Submodule.span I.E (lamX I x : Set (Fin I.n → I.E)) = ⊤ ∧ (∀ y, y ∈ lamX I x ↔ ∀ z ∈ lamX I x, Formalism.UG.hform (starRingEnd I.E) I.J z y ∈ (algebraMap (𝓞 I.E) I.E).range) ∧ ∀ k : I.GA, k.2 ∈ I.Kset → lamX I (x * k) = lamX I x := by
  intro I x
  have hmem : ∀ (x' : I.GA) (y : Fin I.n → I.E),
      y ∈ Formalism.UG.CS.globLat (x'.2 : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) I.L ↔
        I.fmat x'.2⁻¹ *ᵥ (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (y i)) ∈ I.Lf := by
    have hL : I.Lf = Formalism.UG.latS (F := I.F) (Af I.F) (IntAf I.F I.E) I.L := by
      show Submodule.span _ _ = Submodule.span _ _
      rw [Set.image_eq_range]
      rfl
    intro x' y
    rw [Formalism.UG.P.csGlob_eq, Formalism.UG.P.adelstab_mem_iff, hL]
    rfl
  have hfin : Module.Finite (𝓞 I.E) I.L := Module.Finite.iff_fg.mpr I.L_fg
  have hlat := Formalism.UG.P.csGlob_lattice (F := I.F) I.L hfin I.L_span
    (x.2 : GL (Fin I.n) (I.E ⊗[I.F] Af I.F))
  have hσ : ((I.cm.sig : I.E →ₐ[I.F] I.E) : I.E →+* I.E) = starRingEnd I.E := rfl
  have hdual' : ∀ y, y ∈ I.L ↔ ∀ z ∈ I.L, Formalism.UG.hform ((I.cm.sig : I.E →ₐ[I.F] I.E) : I.E →+* I.E)
      I.J z y ∈ (algebraMap (𝓞 I.E) I.E).range := by
    rw [hσ]
    exact I.L_dual
  refine ⟨fun y => ?_, ?_, ?_, fun y => ?_, fun k hk => ?_⟩
  · rw [lamX_eq_globLat]
    exact hmem x y
  · rw [lamX_eq_globLat]
    exact hlat.fg
  · rw [lamX_eq_globLat]
    exact hlat.span_eq_top
  · rw [lamX_eq_globLat, ← hσ]
    exact globLat_selfDual I.cm.sig I.J I.L hdual' hfin I.L_span _ x.2.2 y
  · rw [lamX_eq_globLat, lamX_eq_globLat]
    ext y
    rw [hmem, hmem]
    have hk2 : ((k.2⁻¹ : I.Gf) : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) ∈ Formalism.UG.stabGL I.Lf :=
      inv_mem (show ((k.2 : I.Gf) : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) ∈ Formalism.UG.stabGL I.Lf from hk)
    have e1 : I.fmat (x * k).2⁻¹ = I.fmat k.2⁻¹ * I.fmat x.2⁻¹ := by
      rw [Prod.snd_mul, _root_.mul_inv_rev]
      rfl
    rw [e1, ← mulVec_mulVec]
    exact (hk2 _).symm
end GlobalTheory.PointLattice
