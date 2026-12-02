-- Prove2me | solution 1 for UpperTheory.productLevelwise_of_alexanderWhitney
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:06:28.439378+00:00
-- url     : https://prove2.me/submissions/f5519a47-c869-40d1-aa1d-ff4e9e2e32ed

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_5f.hex_34.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsSectionRepresentingRelativeClass
import Definitions.hex_64.hex_fa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsCupProductHomOfCocycleVanishingOnOpen
import Definitions.hex_58.hex_73.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCupProductRealizesProductOfRepresentativ
import Definitions.hex_e4.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveIffTotalQuasiIsoOfTotalModels
import Definitions.hex_6f.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexBotTotalModel
import Definitions.hex_89.hex_4f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCohomologyIsTotalModelOfImage
import Definitions.hex_56.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SupportDoubleComplexIsAdmissible
import Definitions.hex_7c.hex_b8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RelativeCupProductLevelwiseCompat
import Definitions.hex_de.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TotalExactOfColumnExact
import Definitions.hex_f0.hex_b5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ProductLevelwiseOfAlexanderWhitney
import Theorems.hex_b5.hex_d2.Thm_UpperTheory_bijective_iff_totalQuasiIso_of_totalModels
import Theorems.hex_ba.hex_78.Thm_UpperTheory_exists_cupProduct_hom_of_cocycle_vanishing_on_open
import Theorems.hex_45.hex_e7.Thm_UpperTheory_exists_section_representing_relativeClass
import Theorems.hex_be.hex_45.Thm_UpperTheory_relativeCohomology_isTotalModel_of_image
import Theorems.hex_55.hex_6d.Thm_UpperTheory_relativeCupProduct_levelwise_compat
import Theorems.hex_6c.hex_ea.Thm_UpperTheory_relativeCupProduct_realizes_product_of_representative
import Theorems.hex_d1.hex_d9.Thm_UpperTheory_supportDoubleComplex_bot_totalModel
import Theorems.hex_08.hex_5f.Thm_UpperTheory_supportDoubleComplex_isAdmissible
import Theorems.hex_07.hex_e1.Thm_UpperTheory_totalExact_of_columnExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd
private theorem key (aw : LeafAW) (q : ℕ) [NeZero q] {X : Scheme.{0}} (U : X.Opens) {E : Spc}
    (π : E ⟶ sch.obj X) (m j i : ℤ) (c : Hs q (opn U) m j) (β : Sec ((res _ (tw q j)).X m) X)
    (hβ : IsRep U β c.1)
    (Φ : (famDC (Sub.bot E) (res _ (tw q i)) 0).Hom
      (famDC (Sub.img (E := E) (pullback.fst π (sch.map U.ι))) (res _ (tw q (i + j))) m))
    (hP : IsProd (twPair q i j) π β Φ) (hO : Φ.Ok) :
    (∀ n : ℤ, Function.Bijective fun a : Ht q E n i =>
      Hs.act q (P := abv U π) a (Hs.pull q (abvMap U π) _ _ c)) ↔ Φ.TotEx := by
  exact UpperTheory.bijective_iff_totalQuasiIso_of_totalModels _ _ Φ (UpperTheory.supportDoubleComplex_isAdmissible _ _ _ _ _) (UpperTheory.supportDoubleComplex_isAdmissible _ _ _ _ _) hO
    (fun n => Ht q E n i) (fun n => ↥(Hs q (abv U π) (n + m) (i + j)))
    (fun n x a => HRel x a) (fun n x b => SRel x (b : Ht q (dbl (abv U π)) (n + m) (i + j)))
    (fun n a => Hs.act q (P := abv U π) a (Hs.pull q (abvMap U π) _ _ c))
    (fun n => UpperTheory.supportDoubleComplex_bot_totalModel _ _ _ n) (fun n => UpperTheory.relativeCohomology_isTotalModel_of_image q (abv U π) (i + j) m n (n + m) rfl)
    (fun n x a h => UpperTheory.relativeCupProduct_realizes_product_of_representative aw q U π m j i n c β hβ Φ hP x a h)
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd
namespace UpperTheory
theorem _root_.solution :
    LeafAW → LeafPrdLevel := by
  intro aw _ q _ X U E π m j c hlev n i
  obtain ⟨β, hβ⟩ := UpperTheory.exists_section_representing_relativeClass q X U m j c
  obtain ⟨Φ, hP, hO⟩ := UpperTheory.exists_cupProduct_hom_of_cocycle_vanishing_on_open _ (twPair q i j) U π m β hβ.1 hβ.2.1
  have hT : Φ.TotEx := by
    refine UpperTheory.totalExact_of_columnExact _ _ Φ (UpperTheory.supportDoubleComplex_isAdmissible _ _ _ _ _) (UpperTheory.supportDoubleComplex_isAdmissible _ _ _ _ _) hO ?_
    intro p
    obtain ⟨Ψ, hPΨ, hOΨ⟩ := UpperTheory.exists_cupProduct_hom_of_cocycle_vanishing_on_open _ (twPair q i j) U
      (disc.map (π.app (op { len := p }))) m β hβ.1 hβ.2.1
    refine UpperTheory.relativeCupProduct_levelwise_compat _ (twPair q i j) U π m β p Φ Ψ hP hPΨ ?_
    exact (key aw q U (disc.map (π.app (op { len := p }))) m j i c β hβ Ψ hPΨ hOΨ).1
      (fun n' => hlev (op { len := p }) n' i)
  exact (key aw q U π m j i c β hβ Φ hP hO).2 hT n
end UpperTheory
