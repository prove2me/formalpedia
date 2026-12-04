-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ColLevel.lat_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:32:38.131227+00:00
-- url     : https://prove2.me/submissions/704f898b-8273-435e-b0ca-42dfcd1e2acf

import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
import Theorems.hex_ea.hex_42.Thm_Formalism_BasicNotions_Spaces_hermitianForm_base_coordinates
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_mem_intOE_of_inclE
import Theorems.hex_eb.hex_36.Thm_Formalism_UG_P_csScale_glob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
namespace ColLevel
theorem _root_.solution {R : Formalism.BasicNotions.Ranks} {sp : Formalism.BasicNotions.Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hcp : ι → Formalism.BasicNotions.HCParam R} {C : Formalism.BasicNotions.ColumnChain R ι hcp}
    {A : Formalism.BasicNotions.ColumnsAtT R C} {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    (L : Formalism.BasicNotions.ColLevel R F E sp gp C A clsLat) (c : C.cls 0)
    {x y : (sp.X 0).V} (hx : x ∈ clsLat 0 c) (hy : y ∈ clsLat 0 c) :
    (sp.X 0).hT x y ∈ (algebraMap (𝓞 E) E).range := by
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  apply mem_intOE_of_inclE F E
  have hm : ∀ a ∈ L.Lb, ∀ b ∈ L.Lb,
      IsIntegral ℤ (((1 : ℤ) : E) * hform (sp.cm.sig : E →+* E) sp.gram0 a b) := by
    intro a ha b hb
    obtain ⟨o, ho⟩ := L.Lb_int b hb a ha
    rw [Int.cast_one, one_mul, ← ho]
    exact RingOfIntegers.isIntegral_coe o
  have hglob : ∀ z ∈ clsLat 0 c,
      sp.crd0 z ∈ Formalism.UG.CS.globLat (L.y c : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) L.Lb := by
    intro z hz
    show _ ∈ latS (F := F) (FiniteAdeleRing (𝓞 F) F) _ L.Lb
    refine ((L.y_lat c _).1 ?_)
    exact Submodule.subset_span ⟨sp.crd0 z, ⟨z, hz, rfl⟩, rfl⟩
  have key := Formalism.UG.P.csScale_glob sp.cm.sig sp.gram0 L.Lb 1 hm (L.y c) (L.y c).2 (hglob x hx) (hglob y hy)
  rw [Int.cast_one, one_mul] at key
  rw [sp.hermitianForm_base_coordinates]
  exact key
end ColLevel
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
