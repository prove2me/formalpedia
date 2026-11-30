-- Prove2me | solution 1 for M4aHerbrand.exists_hom_adicCompletion_res_decomp_ideles_apply
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:09.007888+00:00
-- url     : https://prove2.me/submissions/a6f2bc20-7d1d-5a6e-bfcb-b00f459ee960

import Mathlib
import Definitions.hex_2a.hex_4f.Def_M4aHerbrand_SIdeleClassGroup
import Definitions.hex_8d.hex_3f.Def_NumberField_PlaceDecompositionAction
import Definitions.hex_69.hex_ff.Def_NumberField_ArchimedeanIdeleModule
import Definitions.hex_aa.hex_d0.Def_NumberField_SIdeleModule
import Definitions.hex_5d.hex_1d.Def_NumberField_PlaceAbove
import Definitions.hex_a5.hex_f6.Def_ExtCitation_LocalLevel_FundamentalClass
import Theorems.hex_32.hex_88.Thm_M4aHerbrand_subsingleton_ideleGaloisDescent
import Theorems.hex_d6.hex_c9.Thm_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_snd_apply
import Theorems.hex_10.hex_50.Thm_M4aHerbrand_GenuineDescent_genuineDescentDatum_act_fst_apply
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

p2m_attr_erase "ext" "IsDedekindDomain.HeightOneSpectrum.adicCompletion.ext"
p2m_attr_erase "ext" "NumberField.InfinitePlace.Completion.ext"
namespace P2MW.S_M4aHerbrand_exists_hom_adicCompletion_res_decomp_ideles_apply
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 6400000
p2m_open "CategoryTheory NumberField IsDedekindDomain M4aHerbrand P2MW.S_M4aHerbrand_exists_hom_adicCompletion_res_decomp_ideles_apply.M4aHerbrand"
open scoped NumberField.PlaceDecomp

namespace M4aHerbrand
p2m_export "M4aHerbrand" "infPart finPart IdeleGaloisDescent subsingleton_ideleGaloisDescent GenuineDescent.genuineDescentDatum_act_snd_apply GenuineDescent.genuineDescentDatum GenuineDescent.genuineDescentDatum_act_fst_apply"
namespace IotaHomProof
p2m_open "M4aHerbrand"

open scoped NumberField.PlaceTransport

variable {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

omit [NumberField E] in

theorem smul_eq_of_mem_decomp (w : HeightOneSpectrum (𝓞 F)) (σ : F ≃ₐ[E] F)
    (hσ : σ ∈ NumberField.PlaceDecomp.decomp E F w) : σ • w = w := by
  apply HeightOneSpectrum.ext
  ext x
  rw [NumberField.PlaceTransport.mem_smul_asIdeal_iff, ← HeightOneSpectrum.intValuation_lt_one_iff_mem,
    ← HeightOneSpectrum.intValuation_lt_one_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := F),
    ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
  change w.valuation F (σ⁻¹ (algebraMap (𝓞 F) F x)) < 1 ↔ w.valuation F (algebraMap (𝓞 F) F x) < 1
  rw [NumberField.PlaceDecomp.valuation_apply_of_mem σ⁻¹ (inv_mem hσ)]

omit [NumberField E] in

theorem transport_eq_smul (w : HeightOneSpectrum (𝓞 F)) (σ : NumberField.PlaceDecomp.decomp E F w)
    (h : (σ : F ≃ₐ[E] F) • w = w) (x : w.adicCompletion F) :
    NumberField.PlaceTransport.transport (σ : F ≃ₐ[E] F) h x = σ • x := by
  apply IsDedekindDomain.HeightOneSpectrum.adicCompletion.ext
  rw [NumberField.PlaceTransport.transport_apply, NumberField.PlaceDecomp.smul_def, NumberField.PlaceDecomp.actRingEquiv_apply]

theorem iota_smul (D : IdeleGaloisDescent (𝓞 F) E F)
    (ι : ∀ w : HeightOneSpectrum (𝓞 F), (w.adicCompletion F)ˣ →* (AdeleRing (𝓞 F) F)ˣ)
    (hι : ∀ (w : HeightOneSpectrum (𝓞 F)) (x : (w.adicCompletion F)ˣ),
      finPart w (ι w x) = x ∧ (∀ w' : HeightOneSpectrum (𝓞 F), w' ≠ w → finPart w' (ι w x) = 1) ∧ infPart (ι w x) = 1)
    (w : HeightOneSpectrum (𝓞 F)) (σ : NumberField.PlaceDecomp.decomp E F w) (x : (w.adicCompletion F)ˣ) :
    ι w (σ • x) = D.unitsAct (σ : F ≃ₐ[E] F) (ι w x) := by
  haveI := M4aHerbrand.subsingleton_ideleGaloisDescent (𝓞 F) E F
  obtain rfl : D = GenuineDescent.genuineDescentDatum E F := Subsingleton.elim _ _
  have hfix : (σ : F ≃ₐ[E] F) • w = w := smul_eq_of_mem_decomp w (σ : F ≃ₐ[E] F) σ.property

  have hfin : ∀ (w₀ : HeightOneSpectrum (𝓞 F)) (y : (w₀.adicCompletion F)ˣ),
      ((ι w₀ y : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F).2 w₀ = (y : w₀.adicCompletion F) :=
    fun w₀ y => congrArg Units.val (hι w₀ y).1
  have hfin' : ∀ (w₀ w' : HeightOneSpectrum (𝓞 F)) (y : (w₀.adicCompletion F)ˣ), w' ≠ w₀ →
      ((ι w₀ y : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F).2 w' = 1 :=
    fun w₀ w' y hne => congrArg Units.val ((hι w₀ y).2.1 w' hne)
  have hinf : ∀ (w₀ : HeightOneSpectrum (𝓞 F)) (y : (w₀.adicCompletion F)ˣ),
      ((ι w₀ y : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F).1 = 1 :=
    fun w₀ y => congrArg Units.val (hι w₀ y).2.2
  apply Units.ext
  change ((ι w (σ • x) : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F)
    = (GenuineDescent.genuineDescentDatum E F).act (σ : F ≃ₐ[E] F) ((ι w x : (AdeleRing (𝓞 F) F)ˣ) : AdeleRing (𝓞 F) F)
  refine Prod.ext ?_ ?_
  ·
    funext v
    rw [hinf, M4aHerbrand.GenuineDescent.genuineDescentDatum_act_fst_apply E F (σ : F ≃ₐ[E] F) _ (smul_inv_smul (σ : F ≃ₐ[E] F) v),
      hinf]
    exact (map_one (NumberField.InfinitePlaceTransport.transport (σ : F ≃ₐ[E] F) (smul_inv_smul (σ : F ≃ₐ[E] F) v))).symm
  ·
    refine DFunLike.ext _ _ fun w' => ?_
    rcases eq_or_ne w' w with rfl | hne
    · rw [hfin, M4aHerbrand.GenuineDescent.genuineDescentDatum_act_snd_apply E F (σ : F ≃ₐ[E] F) _ hfix, hfin,
        transport_eq_smul w' σ hfix, NumberField.PlaceDecomp.coe_smul_units]
    · have hne' : (σ : F ≃ₐ[E] F)⁻¹ • w' ≠ w := fun h =>
        hne ((smul_inv_smul (σ : F ≃ₐ[E] F) w').symm.trans ((congrArg ((σ : F ≃ₐ[E] F) • ·) h).trans hfix))
      rw [hfin' w w' _ hne, M4aHerbrand.GenuineDescent.genuineDescentDatum_act_snd_apply E F (σ : F ≃ₐ[E] F) _
        (smul_inv_smul (σ : F ≃ₐ[E] F) w'), hfin' w _ _ hne', map_one]

noncomputable def iotaHom (D : IdeleGaloisDescent (𝓞 F) E F)
    [MulDistribMulAction (F ≃ₐ[E] F) (AdeleRing (𝓞 F) F)ˣ]
    (hactI : ∀ (g : F ≃ₐ[E] F) (x : (AdeleRing (𝓞 F) F)ˣ), g • x = D.unitsAct g x)
    (ι : ∀ w : HeightOneSpectrum (𝓞 F), (w.adicCompletion F)ˣ →* (AdeleRing (𝓞 F) F)ˣ)
    (hι : ∀ (w : HeightOneSpectrum (𝓞 F)) (x : (w.adicCompletion F)ˣ),
      finPart w (ι w x) = x ∧ (∀ w' : HeightOneSpectrum (𝓞 F), w' ≠ w → finPart w' (ι w x) = 1) ∧ infPart (ι w x) = 1)
    (w : HeightOneSpectrum (𝓞 F)) :
    Rep.ofMulDistribMulAction (↥(NumberField.PlaceDecomp.decomp E F w)) (w.adicCompletion F)ˣ ⟶
      Rep.res (NumberField.PlaceDecomp.decomp E F w).subtype
        (Rep.ofMulDistribMulAction (F ≃ₐ[E] F) (AdeleRing (𝓞 F) F)ˣ) :=
  Rep.ofHom ⟨(MonoidHom.toAdditive (ι w)).toIntLinearMap, fun g => LinearMap.ext fun a => by
    change Additive.ofMul (ι w (g • Additive.toMul a)) = Additive.ofMul ((g : F ≃ₐ[E] F) • ι w (Additive.toMul a))
    rw [iota_smul D ι hι w g, hactI]⟩

theorem iotaHom_hom_apply (D : IdeleGaloisDescent (𝓞 F) E F)
    [MulDistribMulAction (F ≃ₐ[E] F) (AdeleRing (𝓞 F) F)ˣ]
    (hactI : ∀ (g : F ≃ₐ[E] F) (x : (AdeleRing (𝓞 F) F)ˣ), g • x = D.unitsAct g x)
    (ι : ∀ w : HeightOneSpectrum (𝓞 F), (w.adicCompletion F)ˣ →* (AdeleRing (𝓞 F) F)ˣ)
    (hι : ∀ (w : HeightOneSpectrum (𝓞 F)) (x : (w.adicCompletion F)ˣ),
      finPart w (ι w x) = x ∧ (∀ w' : HeightOneSpectrum (𝓞 F), w' ≠ w → finPart w' (ι w x) = 1) ∧ infPart (ι w x) = 1)
    (w : HeightOneSpectrum (𝓞 F)) (x : (w.adicCompletion F)ˣ) :
    (iotaHom D hactI ι hι w).hom (Additive.ofMul x) = Additive.ofMul (ι w x) := rfl

end M4aHerbrand.IotaHomProof

theorem solution
    (E F : Type) [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [IsGalois E F]
    (D : IdeleGaloisDescent (𝓞 F) E F)
    [MulDistribMulAction (F ≃ₐ[E] F) (AdeleRing (𝓞 F) F)ˣ] (hactI : ∀ (g : F ≃ₐ[E] F) (x : (AdeleRing (𝓞 F) F)ˣ), g • x = D.unitsAct g x)
    (ι : ∀ w : HeightOneSpectrum (𝓞 F), (w.adicCompletion F)ˣ →* (AdeleRing (𝓞 F) F)ˣ)
    (hι : ∀ (w : HeightOneSpectrum (𝓞 F)) (x : (w.adicCompletion F)ˣ),
      finPart w (ι w x) = x ∧ (∀ w' : HeightOneSpectrum (𝓞 F), w' ≠ w → finPart w' (ι w x) = 1) ∧ infPart (ι w x) = 1) :
    ∃ ιD : ∀ w : HeightOneSpectrum (𝓞 F),
        Rep.ofMulDistribMulAction (↥(NumberField.PlaceDecomp.decomp E F w)) (w.adicCompletion F)ˣ ⟶
          Rep.res (NumberField.PlaceDecomp.decomp E F w).subtype (Rep.ofMulDistribMulAction (F ≃ₐ[E] F) (AdeleRing (𝓞 F) F)ˣ),
      ∀ (w : HeightOneSpectrum (𝓞 F)) (x : (w.adicCompletion F)ˣ), (ιD w).hom (Additive.ofMul x) = Additive.ofMul (ι w x) := by
  exact ⟨fun w => M4aHerbrand.IotaHomProof.iotaHom D hactI ι hι w,
    fun w x => M4aHerbrand.IotaHomProof.iotaHom_hom_apply D hactI ι hι w x⟩

end S_M4aHerbrand_exists_hom_adicCompletion_res_decomp_ideles_apply
end P2MW
export P2MW.S_M4aHerbrand_exists_hom_adicCompletion_res_decomp_ideles_apply (solution)
