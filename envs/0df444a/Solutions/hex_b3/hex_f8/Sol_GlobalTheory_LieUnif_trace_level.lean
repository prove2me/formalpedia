-- Prove2me | solution 1 for GlobalTheory.LieUnif.trace_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:55.462022+00:00
-- url     : https://prove2.me/submissions/fd137543-de8e-4167-a7f3-3d1911e11a97

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_c4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroup
import Theorems.hex_9d.hex_1e.Thm_GlobalTheory_LieUnif_trace_add_of_exact
import Theorems.hex_26.hex_33.Thm_GlobalTheory_LieUnif_trace_lie
import Theorems.hex_b0.hex_ed.Thm_GlobalTheory_LieUnif_map_surjective
import Theorems.hex_f9.hex_da.Thm_GlobalTheory_ConstBasis_map_surjective
import Theorems.hex_4c.hex_96.Thm_GlobalTheory_ConstLie_Tr_inj
import Theorems.hex_88.hex_9a.Thm_GlobalTheory_Serre_Lie_map_kernel
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieUnif
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre GlobalTheory.EigenSplit Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
open scoped CategoryTheory.Obj
namespace GlobalTheory.LieUnif
theorem _root_.solution {A O : Type} [CommRing A] [IsLocalRing A] [CommRing O] {K G B : Over (Sp A)} [GrpObj K] [GrpObj G]
    [GrpObj B] [IsCommMonObj K] [IsCommMonObj G] [IsCommMonObj B] {aK : OAct O K} {aG : OAct O G} {aB : OAct O B}
    {i : K ⟶ G} {q : G ⟶ B} (hi : IsLinearHom aK aG i) (hq : IsLinearHom aG aB q)
    (hk : IsPullback i (toUnit K) q η[B]) [Smooth q.left] {r g h : ℕ} {vK : Fin r → (epsR A ⟶ K)}
    {vG : Fin g → (epsR A ⟶ G)} {vB : Fin h → (epsR A ⟶ B)} (hvK : IsLieBasis vK) (hvG : IsLieBasis vG)
    (hvB : IsLieBasis vB) (x : O) (MK : Matrix (Fin r) (Fin r) A) (MG : Matrix (Fin g) (Fin g) A)
    (MB : Matrix (Fin h) (Fin h) A) (hMK : ∀ c, prodPts (c ᵥ* MK) vK = prodPts c vK ≫ aK.act x)
    (hMG : ∀ c, prodPts (c ᵥ* MG) vG = prodPts c vG ≫ aG.act x)
    (hMB : ∀ c, prodPts (c ᵥ* MB) vB = prodPts c vB ≫ aB.act x) :
    MG.trace = MK.trace + MB.trace := by
  have := hi.isMonHom
  have := hq.isMonHom
  haveI := Module.Free.of_basis (Lie.basis aK hvK)
  haveI := Module.Finite.of_basis (Lie.basis aK hvK)
  haveI := Module.Free.of_basis (Lie.basis aG hvG)
  haveI := Module.Finite.of_basis (Lie.basis aG hvG)
  haveI := Module.Free.of_basis (Lie.basis aB hvB)
  haveI := Module.Finite.of_basis (Lie.basis aB hvB)
  obtain ⟨inj, ex⟩ := Lie.map_kernel (a := aG) (b := aB) (c := aK) hk
  rw [← trace_lie hvK aK x MK hMK, ← trace_lie hvG aG x MG hMG, ← trace_lie hvB aB x MB hMB]
  exact trace_add_of_exact (Lie.map aK aG i) (Lie.map aG aB q) inj ex (map_surjective _ _ _) _ _ _
    (LinearMap.ext fun v => (Lie.map_act_smul hi x v).symm) (LinearMap.ext fun v => Lie.map_act_smul hq x v)
end GlobalTheory.LieUnif
