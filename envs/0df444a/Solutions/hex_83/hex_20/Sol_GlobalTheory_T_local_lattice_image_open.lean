-- Prove2me | solution 1 for GlobalTheory.T.local_lattice_image_open
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:20:21.523866+00:00
-- url     : https://prove2.me/submissions/91121118-a348-4c9f-9c02-09c59044cef8

import Mathlib
import Definitions.hex_c0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeImageOpen
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_61.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeImageOpenStatement
import Theorems.hex_0d.hex_4e.Thm_GlobalTheory_LatOpenCptAny_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000
theorem solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) {n d : ℕ}
    (X : Spc F E n) (W : Spc F E d) (r s r' s' : ℕ), X.IsHerm σ B r s → W.IsSkew σ B r' s' →
    ∀ (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F X.J) (incM F W.J)) (Fin n × Fin d)) (v : Pl F),
      IsOpen (((latAtV X W v).map (GlobalTheory.LatVac.locCo co v) : AddSubgroup ((Fin n × Fin d → Fv F v) × (Fin n × Fin d → Fv F v))) :
        Set ((Fin n × Fin d → Fv F v) × (Fin n × Fin d → Fv F v))) ∧
      IsCompact (((latAtV X W v).map (GlobalTheory.LatVac.locCo co v) : AddSubgroup ((Fin n × Fin d → Fv F v) × (Fin n × Fin d → Fv F v))) :
        Set ((Fin n × Fin d → Fv F v) × (Fin n × Fin d → Fv F v))) := by
  first | exact @GlobalTheory.LatOpenCptAny.main | exact GlobalTheory.LatOpenCptAny.main | (intros; apply GlobalTheory.LatOpenCptAny.main <;> assumption)
