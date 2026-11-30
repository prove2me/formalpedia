-- Prove2me | solution 2 for Formalism.L2.Fam.ThC.gram_basC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T07:07:21.372683+00:00
-- url     : https://prove2.me/submissions/5cf17ab1-5796-401b-92de-753a408a5529

import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem solution (V : HSp D) (τ : D.what₂.Tau) :
    ((basC V).map (tauE D τ))ᴴ * gramAt D V τ * (basC V).map (tauE D τ) =
      Matrix.diagonal fun i => (lenAt V τ i : ℂ) := by
  have : IsCMField D.host.E := D.host.isCMField_hostE
  set v := (orth_basis V).choose with hvdef
  have hv := (orth_basis V).choose_spec
  have hτ : ∀ e : D.host.E, tauE D τ (star e) = starRingEnd ℂ (tauE D τ e) := fun e =>
    IsCMField.complexEmbedding_complexConj D.host.E (tauE D τ) e
  have hexp : ∀ k l, V.hT (v k) (v l) =
      ∑ i, ∑ j, star (basC V i k) * HSpace.gram V i j * basC V j l := by
    intro k l
    conv_lhs => rw [← V.frame.sum_repr (v k), ← V.frame.sum_repr (v l)]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      basC, HSpace.gram, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [RingHom.id_apply, starRingEnd_apply, hvdef]
    ring
  ext k l
  have hL : (((basC V).map (tauE D τ))ᴴ * gramAt D V τ * (basC V).map (tauE D τ)) k l =
      tauE D τ (V.hT (v k) (v l)) := by
    rw [hexp]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, gramAt, map_sum, map_mul, hτ,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  rw [hL, Matrix.diagonal_apply]
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    have hs : star (V.hT (v k) (v k)) = V.hT (v k) (v k) :=
      LinearMap.isSymm_def.1 V.herm (v k) (v k)
    have hr : starRingEnd ℂ (tauE D τ (V.hT (v k) (v k))) = tauE D τ (V.hT (v k) (v k)) := by
      rw [← hτ, hs]
    have him := Complex.conj_eq_iff_im.1 hr
    apply Complex.ext
    · simp [lenAt, hvdef]
    · simp [him]
  · rw [if_neg hkl, hv.2.1 k l hkl, map_zero]

