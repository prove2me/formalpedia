-- Prove2me | solution 1 for GlobalTheory.UnifEvery.ind_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:40:29.580276+00:00
-- url     : https://prove2.me/submissions/2315f8a3-7c80-4f16-b3f7-d1598277b33c

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_bc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitDeterminantCongruentElement
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalVectorMemIdealCompletedLatticeIffStatement
import Definitions.hex_aa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLatticeCongruence
import Definitions.hex_a0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeAutomorphismModHalfLevelStatement
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Definitions.hex_47.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqOneOfCovolumeIdentity
import Theorems.hex_1c.hex_1f.Thm_Formalism_L2_Pj_liftLa_spec
import Theorems.hex_ec.hex_7a.Thm_GlobalTheory_AdLat_inv_mulVec_mem_hat
import Theorems.hex_ca.hex_b6.Thm_GlobalTheory_Member_AALev_congruences_agree
import Theorems.hex_9b.hex_19.Thm_GlobalTheory_Member_latG_lattice_and_completion
import Theorems.hex_dd.hex_53.Thm_GlobalTheory_RecDict_det_finHom_norm
import Theorems.hex_ae.hex_6a.Thm_GlobalTheory_UnifEvery_iA_mem
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_UnifEvery_iA_nat
import Theorems.hex_2a.hex_79.Thm_GlobalTheory_UnifEvery_ind_one_of
import Theorems.hex_07.hex_5a.Thm_GlobalTheory_UnifEvery_iota_mem_idl
import Theorems.hex_d2.hex_bc.Thm_GlobalTheory_UnifEvery_map_smul_top
import Theorems.hex_23.hex_6e.Thm_GlobalTheory_UnifEvery_nsmul_mem_idl
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_UnifEvery_smul_mem_idl
import Theorems.hex_a4.hex_fa.Thm_GlobalTheory_UnifEvery_smul_mem_latHat
import Theorems.hex_92.hex_76.Thm_GlobalTheory_UnifEvery_sub_mem_idl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
namespace GlobalTheory.RecDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem finHom_inv_mulVec_mem {D : D7} (V : HSp D) (k : GA D V)
    (hk : ∀ z ∈ latHat V, (finHom V k).1.mulVec z ∈ latHat V) :
    ∀ z ∈ latHat V, (finHom V k⁻¹).1.mulVec z ∈ latHat V := by
  let L : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E) :=
    V.L0.map (V.frame.equivFun.toLinearMap.restrictScalars (𝓞 D.host.E))
  have hL : latHat V = GlobalTheory.AdLat.hat D.host.F (L : Set (Fin V.rank → D.host.E)) := by
    unfold Formalism.L2.Pj.latHat GlobalTheory.AdLat.hat
    congr 1
    ext z
    constructor
    · rintro ⟨a, ha, x, hx, rfl⟩
      exact ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a, ha, x, hx, rfl⟩
  have hfg : L.FG := V.standardTuple_isLattice.fg.map _
  have hsp : Submodule.span D.host.E (L : Set (Fin V.rank → D.host.E)) = ⊤ := by
    have : (L : Set (Fin V.rank → D.host.E)) = V.frame.equivFun.toLinearMap '' (V.L0 : Set V.V) := rfl
    rw [this, Submodule.span_image, V.standardTuple_isLattice.span_eq_top, Submodule.map_top, LinearEquiv.range]
  let c : D.host.E ≃ₐ[D.host.F] D.host.E :=
    AlgEquiv.ofBijective D.sp.cm.sig (D.sp.cm.sig.bijective)
  rw [hL] at hk ⊢
  rw [map_inv]
  exact GlobalTheory.AdLat.inv_mulVec_mem_hat _ _ _ L (finHom V k) c hfg hsp hk (det_finHom_norm V k)
end GlobalTheory.RecDict
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
section Lev
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} (l : Level H)
theorem span_ne : Ideal.span {(l.M : 𝓞 D.host.E)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
  have := l.three_le
  omega
end Lev
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
section Lev
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} (l : Level H)
theorem Mc_ne : Mc l ≠ ⊥ := fun h => span_ne l (by rw [← l.prod, show l.Mb.map _ = ⊥ from h, Ideal.mul_bot])
end Lev
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
theorem finHom_mul (κ κ' : GA D V) (z : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E) :
    (finHom V (κ * κ')).1 *ᵥ z = (finHom V κ).1 *ᵥ ((finHom V κ').1 *ᵥ z) := by
  rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem iA_add (a b : 𝓞 D.host.E) : iA D (a + b) = iA D a + iA D b := by
  simp [iA, TensorProduct.tmul_add]
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem iA_one : iA D 1 = 1 := by simp [iA, Algebra.TensorProduct.one_def]
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
theorem halfVec_eq (b : 𝓞 D.host.E) (z : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E) :
    halfVec V b z = iA D b • z := rfl
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem iA_mul (a b : 𝓞 D.host.E) : iA D (a * b) = iA D a * iA D b := by
  simp [iA, Algebra.TensorProduct.tmul_mul_tmul]
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
theorem latGHat_one (V : HSp D) : latGHat V 1 = GlobalTheory.AdLat.hat D.host.F (latG V 1 : Set (Fin V.rank → D.host.E)) :=
  (GlobalTheory.Member.latG_lattice_and_completion D V 1).2.2.2.2.1
end GlobalTheory.UnifEvery
end
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
namespace GlobalTheory.Member.AALev
open GlobalTheory.AdLat
open scoped nonZeroDivisors
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]
theorem hat_smul_adele (L : Set (Fin n → E)) (c : FiniteAdeleRing (𝓞 F) F)
    (hc : ∀ v, c v ∈ v.adicCompletionIntegers F) {z : Fin n → RA F E} (hz : z ∈ hat F L) :
    (c ⊗ₜ[F] (1 : E) : RA F E) • z ∈ hat F L := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, x, hx, rfl⟩ := hz
    refine AddSubgroup.subset_closure ⟨c * a, fun v => mul_mem (hc v) (ha v), x, hx, ?_⟩
    funext i
    change (c ⊗ₜ[F] (1 : E) : RA F E) * a ⊗ₜ x i = (c * a) ⊗ₜ x i
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx
end General
end GlobalTheory.Member.AALev
end
section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
namespace GlobalTheory.Member.AALev
open GlobalTheory.AdLat
open scoped nonZeroDivisors
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]
theorem hat_smul_int (L : Submodule (𝓞 E) (Fin n → E)) (b : 𝓞 E) {z : Fin n → RA F E}
    (hz : z ∈ hat F (L : Set (Fin n → E))) :
    ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (b : E) : RA F E) • z ∈ hat F (L : Set (Fin n → E)) := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, x, hx, rfl⟩ := hz
    refine AddSubgroup.subset_closure ⟨a, ha, b • x, L.smul_mem b hx, ?_⟩
    funext i
    change ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (b : E) : RA F E) * a ⊗ₜ x i = a ⊗ₜ ((b : E) * x i)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx
end General
end GlobalTheory.Member.AALev
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
theorem smul_mem_hat {n : ℕ} (L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) {y : Af D.host.F ⊗[D.host.F] D.host.E}
    (hy : y ∈ intAE D) {z : Fin n → Af D.host.F ⊗[D.host.F] D.host.E}
    (hz : z ∈ GlobalTheory.AdLat.hat D.host.F (L : Set (Fin n → D.host.E))) :
    y • z ∈ GlobalTheory.AdLat.hat D.host.F (L : Set (Fin n → D.host.E)) := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, x, rfl⟩ := hy
    have h := GlobalTheory.Member.AALev.hat_smul_adele _ a ha (GlobalTheory.Member.AALev.hat_smul_int L x hz)
    rwa [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
  | zero => rw [zero_smul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_smul]; exact add_mem hx hy
  | neg x _ hx => rw [neg_smul]; exact neg_mem hx
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
theorem smul_mem_latGHat {y : Af D.host.F ⊗[D.host.F] D.host.E} (hy : y ∈ intAE D)
    {z : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E} (hz : z ∈ latGHat V 1) : y • z ∈ latGHat V 1 := by
  rw [latGHat_one] at hz ⊢
  exact smul_mem_hat _ hy hz
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
theorem smul_neg_eq {A : Type} [CommRing A] {n : ℕ} (b : A) (x w : Fin n → A) (M : ℕ) (e : b • x = M • w) :
    b • -x = M • -w := by rw [smul_neg, smul_neg, e]
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
theorem smul_idl_eq {I J : Ideal (𝓞 D.host.E)} {M : ℕ} (h : I * J = Ideal.span {(M : 𝓞 D.host.E)}) {b : 𝓞 D.host.E}
    (hb : b ∈ I) {u : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E} (hu : u ∈ idl V J) :
    ∃ w ∈ latGHat V 1, iA D b • u = M • w := by
  induction hu using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨b', hb', z, hz, rfl⟩ := hy
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (h ▸ Ideal.mul_mem_mul hb hb')
    refine ⟨iA D r • z, smul_mem_latGHat (iA_mem r) hz, ?_⟩
    rw [halfVec_eq, smul_smul, ← iA_mul, ← hr, mul_comm, iA_mul, iA_nat, mul_smul, Nat.cast_smul_eq_nsmul]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨w, hw, e⟩ := hx
    obtain ⟨w', hw', e'⟩ := hy
    exact ⟨w + w', add_mem hw hw', by rw [smul_add, smul_add, e, e']⟩
  | neg x _ hx =>
    obtain ⟨w, hw, e⟩ := hx
    exact ⟨-w, neg_mem hw, smul_neg_eq _ _ _ _ e⟩
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
theorem inf_idl {I J : Ideal (𝓞 D.host.E)} {M : ℕ} (h : I * J = Ideal.span {(M : 𝓞 D.host.E)}) (hc : I ⊔ J = ⊤)
    {u : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E} (hI : u ∈ idl V I) (hJ : u ∈ idl V J) :
    ∃ w ∈ latGHat V 1, u = M • w := by
  obtain ⟨m, hm, c, hc', e⟩ := Submodule.mem_sup.1 (hc ▸ Submodule.mem_top : (1 : 𝓞 D.host.E) ∈ I ⊔ J)
  obtain ⟨w, hw, e1⟩ := smul_idl_eq h hm hJ
  obtain ⟨w', hw', e2⟩ := smul_idl_eq (mul_comm I J ▸ h) hc' hI
  refine ⟨w + w', add_mem hw hw', ?_⟩
  rw [smul_add, ← e1, ← e2, ← add_smul, ← iA_add, e, iA_one, one_smul]
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
theorem mem_levSet_one {κ : GA D V} :
    κ ∈ IndefiniteRowSideFullHecke.EmbeddingLevelSets.levSet V 1 ↔ κ ∈ GfC V ∧ ∀ z ∈ latHat V, (finHom V κ).1 *ᵥ z ∈ latHat V := by
  refine and_congr Iff.rfl (forall₂_congr fun z hz => ⟨?_, fun h => ⟨_, sub_mem h hz, (one_smul _ _).symm⟩⟩)
  rintro ⟨y, hy, e⟩
  rw [one_smul, sub_eq_iff_eq_add] at e
  exact e ▸ add_mem hy hz
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
theorem stab_latGHat {κ : GA D V} (h : κ ∈ IndefiniteRowSideFullHecke.EmbeddingLevelSets.levSet V 1) {z : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E}
    (hz : z ∈ latGHat V 1) : (finHom V κ).1 *ᵥ z ∈ latGHat V 1 :=
  (GlobalTheory.Member.AALev.congruences_agree D V κ).1.2 h.2 z hz
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
theorem stab_idl {κ : GA D V} (h : κ ∈ IndefiniteRowSideFullHecke.EmbeddingLevelSets.levSet V 1) {I : Ideal (𝓞 D.host.E)}
    {z : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E} (hz : z ∈ idl V I) : (finHom V κ).1 *ᵥ z ∈ idl V I := by
  induction hz using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨b, hb, z, hz, rfl⟩ := hy
    rw [halfVec_eq, Matrix.mulVec_smul]
    exact smul_mem_idl hb (stab_latGHat h hz)
  | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
  | neg x _ hx => rw [Matrix.mulVec_neg]; exact neg_mem hx
end GlobalTheory.UnifEvery
end
end
section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
section Lev
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} (l : Level H)
variable {l} {ι : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)}
theorem Ind.isLevLift (hι : LatEmb V ι) {γ : LevGrp Dw l} {κ : GA D V} (h : Ind V l ι γ κ) :
    IsLevLift l V ι γ κ := by
  have h1 := mem_levSet_one.1 h.1
  refine ⟨h1.1, ?_, fun a ha a' ha' e => ?_⟩
  · refine Set.Subset.antisymm ?_ fun z hz => ⟨_, GlobalTheory.RecDict.finHom_inv_mulVec_mem V κ h1.2 z hz, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact h1.2 z hz
    · show (finHom V κ).1 *ᵥ _ = z
      rw [← finHom_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.one_mulVec]
  · refine inf_idl l.prod l.coprime ?_ ?_
    · have := add_mem (h.2 a) ((sub_mem_idl hι (liftLa γ a) a').2 (by rw [liftLa_spec, e]))
      rwa [sub_add_sub_cancel] at this
    · exact sub_mem (stab_idl h.1 ((iota_mem_idl hι (Mc_ne l) a).2 ha)) ((iota_mem_idl hι (Mc_ne l) a').2 ha')
end Lev
end GlobalTheory.UnifEvery
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifEvery
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.EmbeddingLevelSets (IsCover)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (LevGrp levDet idealHat CongMod IsInvTame IsLevLift)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (V : HSp D)
variable {V}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} (l : Level H)
variable {l} {ι : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)}
theorem solution (hι : LatEmb V ι) {Kf : Subgroup (GA D V)} (hK : IsLevelK V l.M Kf) (hH : KfHalf V Kf l.M (Mc l))
    (κ : GA D V) : Ind V l ι 1 κ ↔ κ ∈ IndefiniteRowSideFullHecke.EmbeddingLevelSets.levSet V l.M := by
  constructor
  · intro h
    refine (hK κ).1 ((hH κ).2 ⟨h.1.1, ((GlobalTheory.Member.AALev.congruences_agree D V κ).2 l.M (Mc l)).2 fun a ha => ?_⟩)
    rw [← map_smul_top hι] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    exact (h.isLevLift hι).2.2 a ha a ha rfl
  · intro h
    refine ind_one_of hι ⟨h.1, fun z hz => ?_⟩ fun a => ?_
    · obtain ⟨y, hy, e⟩ := h.2 z hz
      exact ⟨l.M • y, nsmul_mem hy _, by rw [one_smul, e]⟩
    · obtain ⟨w, hw, e⟩ := ((GlobalTheory.Member.AALev.congruences_agree D V κ).2 l.M ⊤).1
        (fun b _ z hz => h.2 _ (smul_mem_latHat (iA_mem b) hz)) (ι a)
        (by rw [Submodule.top_smul, ← hι.2]; exact LinearMap.mem_range_self ι a)
      exact e ▸ nsmul_mem_idl hw
