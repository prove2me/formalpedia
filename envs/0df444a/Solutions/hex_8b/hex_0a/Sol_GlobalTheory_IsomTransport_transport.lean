-- Prove2me | solution 1 for GlobalTheory.IsomTransport.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:37.902761+00:00
-- url     : https://prove2.me/submissions/8c28c70e-bb74-4040-9f7c-8cf825640f23

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_18.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabIffLoc
import Theorems.hex_67.hex_12.Thm_GlobalTheory_IsomTransport_conj_unitary
import Theorems.hex_f6.hex_e2.Thm_GlobalTheory_IsomTransport_stab_iff_loc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d3.hex_da.Thm_GlobalTheory_PlaceComp_locMat_mem
import Theorems.hex_43.hex_09.Thm_GlobalTheory_SuppLocal_supp_iff
import Theorems.hex_d0.hex_87.Thm_GlobalTheory_SuppLocal_supp_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsomTransport
namespace GlobalTheory.IsomTransport
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] (hc : CMData F E) (V V' : HSpace E) (v : HeightOneSpectrum (𝓞 F)) (f : AF F ⊗[F] E) (φ : Matrix (Fin V'.rank) (Fin V.rank) (Fv F v ⊗[F] E)) (ψ : Matrix (Fin V.rank) (Fin V'.rank) (Fv F v ⊗[F] E)), IsIdemOf E v f → φ * ψ = 1 → ψ * φ = 1 → (∀ x, x ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := F) V v ↔ φ.mulVec x ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := F) V' v) → (Formalism.UG.cT (sigR (Fv F v) hc.sig) φ * JR (Fv F v) V'.gram : Matrix (Fin V.rank) (Fin V'.rank) (Fv F v ⊗[F] E)) * φ = JR (Fv F v) V.gram → ∀ g, Supp hc V f g → ∃ g', Supp hc V' f g' ∧ (locMat hc V' v g').1 = φ * (locMat hc V v g).1 * ψ ∧ (Stab hc V' g' ↔ Stab hc V g) := by
  intro F E _ _ _ _ _ _ hc V V' v f φ ψ hf h1 h2 hL hJ g hg
  have hu : conjGL φ ψ h1 h2 (locMat hc V v g) ∈ HR (Fv F v) hc.sig V'.gram :=
    conj_unitary _ φ ψ h1 _ _ hJ _ (locMat_mem hc V v g)
  obtain ⟨g', hg', e⟩ := (GlobalTheory.SuppLocal.supp_local F E hc V' v f hf).2.2 _ hu
  have e' : (locMat hc V' v g').1 = φ * (locMat hc V v g).1 * ψ := by rw [e]; rfl
  refine ⟨g', hg', e', ?_⟩
  rw [stab_iff_loc hc V' v g' ((GlobalTheory.SuppLocal.supp_iff hc V' hf g').1 hg').2,
    stab_iff_loc hc V v g ((GlobalTheory.SuppLocal.supp_iff hc V hf g).1 hg).2, e']
  constructor
  · intro hs x
    have := hs (φ.mulVec x)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h2, Matrix.mul_one, ← Matrix.mulVec_mulVec] at this
    rw [hL, hL ((locMat hc V v g).1.mulVec x)]
    exact this
  · intro hs y
    have := hs (ψ.mulVec y)
    rw [hL, hL ((locMat hc V v g).1.mulVec _), Matrix.mulVec_mulVec, h1, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at this
    exact this
end GlobalTheory.IsomTransport
