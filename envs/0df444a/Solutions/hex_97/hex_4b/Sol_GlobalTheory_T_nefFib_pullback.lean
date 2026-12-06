-- Prove2me | solution 1 for GlobalTheory.T.nefFib_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:24:14.675127+00:00
-- url     : https://prove2.me/submissions/4e919a4b-a9ab-45b4-acf8-06c58b9fc39f

import Mathlib
import Definitions.hex_39.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullback
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_07.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullbackStatement
import Definitions.hex_13.hex_95.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ToAbSheafPreservesFiniteLimits
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Theorems.hex_d2.hex_ec.Thm_GlobalTheory_ArInt_appTop_injective_of_denseRange
import Theorems.hex_c5.hex_68.Thm_GlobalTheory_ArInt_isProper_strHom
import Theorems.hex_27.hex_62.Thm_GlobalTheory_ArInt_nefFib_of_primeField
import Theorems.hex_42.hex_b4.Thm_GlobalTheory_ArInt_one_le_dim
import Theorems.hex_70.hex_68.Thm_GlobalTheory_ArInt_topSelf_pull_eq_zero_of_const
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_5c.hex_fb.Thm_GlobalTheory_Flasque_injectiveShortComplex_shortExact
import Theorems.hex_50.hex_73.Thm_GlobalTheory_Kempf_exists_finite_cover_map_toInter_eq_zero
import Theorems.hex_07.hex_ae.Thm_GlobalTheory_Kempf_map_eq_zero_of_map_toInter_eq_zero
import Theorems.hex_d3.hex_a9.Thm_GlobalTheory_ProjFin_interNumOn_eq_residueDegree_mul
import Theorems.hex_69.hex_66.Thm_GlobalTheory_ProperCurve_isProjOver_of_isProper
import Theorems.hex_5e.hex_ab.Thm_GlobalTheory_ProperCurve_locallyQuasiFinite_of_ne
import Theorems.hex_48.hex_80.Thm_GlobalTheory_SheafLES_equivZero_res
import Theorems.hex_eb.hex_d0.Thm_GlobalTheory_SheafLES_map_f_injective_of_surjective
import Theorems.hex_a1.hex_24.Thm_GlobalTheory_SheafLES_map_f_one_injective_of_sections_surjective
import Theorems.hex_16.hex_1e.Thm_GlobalTheory_SheafLES_sections_surjective_of_subsingleton
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_SheafLES_shortExact_map_toAbSheaf
import Theorems.hex_81.hex_b0.Thm_GlobalTheory_SheafPull_higherDirectImagesVanish_of_basis
import Theorems.hex_ae.hex_51.Thm_GlobalTheory_SheafPull_sitePull_bijective_succ
import Theorems.hex_c9.hex_87.Thm_GlobalTheory_SheafPull_sitePull_bijective_zero
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_Twist_isQuasicoherent_twist
import Theorems.hex_0a.hex_f2.Thm_GlobalTheory_hdim_congr
import Theorems.hex_bc.hex_77.Thm_GlobalTheory_hdim_def
import Theorems.hex_c7.hex_14.Thm_GlobalTheory_interNum_congr_cls
import Theorems.hex_24.hex_5d.Thm_GlobalTheory_isNoetherian_of_locallyOfFiniteType_field
import Theorems.hex_43.hex_82.Thm_GlobalTheory_multiDiff_comap
import Theorems.hex_9d.hex_72.Thm_GlobalTheory_topSelf_congr
import Theorems.hex_d6.hex_11.Thm_P2M_GlobalTheory_Flasque_subsingleton_H__of_injective_53c598f24470
import Theorems.hex_b8.hex_4e.Thm_P2M_GlobalTheory_Flasque_subsingleton_H__of_isFlasque_199e9bf4dfbd
import Theorems.hex_06.hex_0c.Thm_P2M_GlobalTheory_SheafLES___equivZero_symm_eq_zero_iff_47a22b9ce459
import Theorems.hex_53.hex_a7.Thm_P2M_GlobalTheory_SheafLES___injective_of_subsingleton_bddba28211f5
import Theorems.hex_70.hex_b0.Thm_P2M_GlobalTheory_SheafLES___res_2b8f5cf68032
import Theorems.hex_f4.hex_91.Thm_P2M_GlobalTheory_SheafLES_subsingleton__430f6995ae54
import Theorems.hex_29.hex_45.Thm_P2M_GlobalTheory_SheafLES_subsingleton__c7111a18855b
import Theorems.hex_25.hex_1b.Thm_P2M_GlobalTheory_SheafLES_subsingleton__one_of_sections_surjective_1c1eac4c541d
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover
import Theorems.hex_24.hex_af.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_cocycle
import Theorems.hex_9a.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_g_self
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
namespace GlobalTheory.PosBaseChange
section Dim
variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [QuasiSober S] [T0Space S] [QuasiSober T] [T0Space T]
  {f : S → T}
section
attribute [local instance low] specializationOrder
end
end Dim
end GlobalTheory.PosBaseChange
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
namespace GlobalTheory.PosBaseChange
section Dim
variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [QuasiSober S] [T0Space S] [QuasiSober T] [T0Space T]
  {f : S → T}
section
attribute [local instance low] specializationOrder
end
end Dim
end GlobalTheory.PosBaseChange
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Chi
variable {X Y : Scheme.{u}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
variable {F G : X.Modules}
end Chi
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Chi
variable {X Y : Scheme.{u}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
variable {F G : X.Modules}
end Chi
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Chi
variable {X Y : Scheme.{u}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
variable {F G : X.Modules}
variable {k}
section PushField
variable [Algebra k Γ(Y, ⊤)] {f : Y ⟶ X}
  (hf : ∀ r : k, f.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Y, ⊤) r) {H : Y.Modules}
end PushField
end Chi
end GlobalTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}
section Finite
attribute [local instance 100] IsFiniteQC.isQuasicoherent
end Finite
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
namespace GlobalTheory
namespace SheafPull
section Space
open SheafLES Flasque
variable {X Y : TopCat.{u}}
end Space
end SheafPull
end GlobalTheory
end
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
namespace GlobalTheory
namespace SheafPull
section Space
open SheafLES Flasque
variable {X Y : TopCat.{u}}
variable [HasExt.{w} (AbSheaf X)] [HasExt.{w'} (AbSheaf Y)]
section Push
variable (f : Y ⟶ X)
variable {f}
omit [HasExt.{w} (AbSheaf X)]
end Push
end Space
end SheafPull
end GlobalTheory
end
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
namespace GlobalTheory
namespace SheafPull
section Space
open SheafLES Flasque
variable {X Y : TopCat.{u}}
variable [HasExt.{w} (AbSheaf X)] [HasExt.{w'} (AbSheaf Y)]
section Push
variable (f : Y ⟶ X)
variable {f}
omit [HasExt.{w} (AbSheaf X)]
end Push
end Space
end SheafPull
end GlobalTheory
end
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w v u
namespace GlobalTheory
namespace Flasque
section Space
variable {X : TopCat.{u}}
variable {J}
end Space
end Flasque
end GlobalTheory
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w v u
namespace GlobalTheory
namespace Flasque
section Space
variable {X : TopCat.{u}}
variable {J}
end Space
end Flasque
end GlobalTheory
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w v u
namespace GlobalTheory
namespace Flasque
section Space
variable {X : TopCat.{u}}
variable {X : TopCat.{u}}
end Space
end Flasque
end GlobalTheory
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
namespace GlobalTheory
namespace SheafPull
section Space
open SheafLES Flasque
variable {X Y : TopCat.{u}}
end Space
end SheafPull
end GlobalTheory
end
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
namespace GlobalTheory
namespace SheafPull
section Space
open SheafLES Flasque
variable {X Y : TopCat.{u}}
end Space
end SheafPull
end GlobalTheory
end
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
namespace GlobalTheory
namespace SheafPull
section Space
open SheafLES Flasque
variable {X Y : TopCat.{u}}
variable [HasExt.{w} (AbSheaf X)] [HasExt.{w'} (AbSheaf Y)]
section Push
variable (f : Y ⟶ X)
end Push
end Space
end SheafPull
end GlobalTheory
end
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
namespace GlobalTheory
namespace SheafPull
section Space
open SheafLES Flasque
variable {X Y : TopCat.{u}}
end Space
end SheafPull
end GlobalTheory
end
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
namespace GlobalTheory
namespace SheafPull
section Space
open SheafLES Flasque
variable {X Y : TopCat.{u}}
variable [HasExt.{w} (AbSheaf X)] [HasExt.{w'} (AbSheaf Y)]
section Push
variable (f : Y ⟶ X)
end Push
end Space
end SheafPull
end GlobalTheory
end
end
section
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
namespace GlobalTheory
namespace SheafPull
section Space
open SheafLES Flasque
variable {X Y : TopCat.{u}}
variable [HasExt.{w} (AbSheaf X)] [HasExt.{w'} (AbSheaf Y)]
section Push
variable (f : Y ⟶ X)
variable {f}
end Push
end Space
end SheafPull
end GlobalTheory
end
end
section
open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry Topology
universe u
noncomputable section
namespace GlobalTheory
namespace AffineVanishing
section Restriction
variable {X Y : TopCat.{u}} {j : Y ⟶ X} (hj : IsOpenEmbedding j)
end Restriction
end AffineVanishing
end GlobalTheory
end
end
section
open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry Topology
universe u
noncomputable section
namespace GlobalTheory
namespace AffineVanishing
section Restriction
variable {X Y : TopCat.{u}} {j : Y ⟶ X} (hj : IsOpenEmbedding j)
end Restriction
end AffineVanishing
end GlobalTheory
end
end
section
open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry Topology
universe u
noncomputable section
namespace GlobalTheory
namespace AffineVanishing
variable {X Y : Scheme.{u}}
end AffineVanishing
end GlobalTheory
end
end
section
open CategoryTheory Limits Opposite TopologicalSpace
universe w u v' u'
noncomputable section
namespace GlobalTheory
namespace Kempf
variable {X : TopCat.{u}}
section Inter
variable (A : Type u') [Category.{v'} A]
variable {A}
end Inter
end Kempf
end GlobalTheory
end
end
section
open CategoryTheory Limits Opposite TopologicalSpace
universe w u v' u'
noncomputable section
namespace GlobalTheory
namespace Kempf
variable {X : TopCat.{u}}
section Inter
variable (A : Type u') [Category.{v'} A]
variable {A}
end Inter
end Kempf
end GlobalTheory
end
end
section
open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry Topology
universe u
noncomputable section
namespace GlobalTheory
namespace AffineVanishing
variable {X Y : Scheme.{u}}
end AffineVanishing
end GlobalTheory
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct
universe u
noncomputable section
namespace GlobalTheory.QCoh
section Qcqs
variable {X : Scheme.{u}} (F : X.Modules) {U W : X.Opens}
end Qcqs
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry Topology
universe u
noncomputable section
namespace GlobalTheory
namespace AffineVanishing
variable {X Y : Scheme.{u}}
end AffineVanishing
end GlobalTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Colimits
variable {J : Type w} [Category.{w'} J]
end Colimits
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Colimits
variable {J : Type w} [Category.{w'} J]
variable [Small.{u} J]
end Colimits
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
namespace GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
section Affine
end Affine
end GlobalTheory.QCoh
end
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
universe t v u
noncomputable section
namespace GlobalTheory
variable {X : Scheme.{u}}
namespace cohOn
section Module
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G H : X.Modules} {U V W : X.Opens} {n : ℕ}
end Module
end cohOn
end GlobalTheory
end
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
universe t v u
noncomputable section
namespace GlobalTheory
variable {X : Scheme.{u}}
namespace cohOn
section Module
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G H : X.Modules} {U V W : X.Opens} {n : ℕ}
variable (U n)
end Module
end cohOn
end GlobalTheory
end
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
universe t v u
noncomputable section
namespace GlobalTheory
variable {X : Scheme.{u}}
namespace cohOn
section Module
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G H : X.Modules} {U V W : X.Opens} {n : ℕ}
end Module
end cohOn
end GlobalTheory
end
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
universe t v u
noncomputable section
namespace GlobalTheory
variable {X : Scheme.{u}}
namespace cohOn
section Products
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] {ι : Type t} (U : X.Opens) (n : ℕ)
end Products
end cohOn
end GlobalTheory
end
end
section
open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry Topology
universe u
noncomputable section
namespace GlobalTheory
namespace AffineVanishing
variable {X Y : Scheme.{u}}
end AffineVanishing
end GlobalTheory
end
end
section
open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry Topology
universe u
noncomputable section
namespace GlobalTheory
open AffineVanishing
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Chi
variable {X Y : Scheme.{u}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
variable {F G : X.Modules}
variable {k}
section Push
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] [Algebra R Γ(Y, ⊤)] (f : Y ⟶ X)
variable (hf : ∀ r : R, f.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) r)
end Push
end Chi
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Chi
variable {X Y : Scheme.{u}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
variable {F G : X.Modules}
variable {k}
section PushField
variable [Algebra k Γ(Y, ⊤)] {f : Y ⟶ X}
  (hf : ∀ r : k, f.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Y, ⊤) r) {H : Y.Modules}
include hf
variable (H)
end PushField
end Chi
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Twists
open CechPic
variable {X Y : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X}
variable {k}
section Push
variable [Algebra k Γ(Y, ⊤)] {f : Y ⟶ X}
  (hf : ∀ r : k, f.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Y, ⊤) r) (H : Y.Modules)
include hf
end Push
end Twists
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Twists
open CechPic
variable {X Y : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X}
variable {k}
section Push
variable [Algebra k Γ(Y, ⊤)] {f : Y ⟶ X}
  (hf : ∀ r : k, f.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Y, ⊤) r) (H : Y.Modules)
include hf
end Push
end Twists
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Twists
open CechPic
variable {X Y : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X}
variable (F)
end Twists
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Prod
open CechPic
variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
end Prod
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Prod
open CechPic
variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
end Prod
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Prod
open CechPic
variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
end Prod
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Prod
open CechPic
variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
end Prod
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Prod
open CechPic
variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
variable {L : ι → LB X}
end Prod
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Prod
open CechPic
variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
variable {L : ι → LB X}
end Prod
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Prod
open CechPic
variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
variable {L : ι → LB X}
end Prod
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Prod
open CechPic
variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
variable {L : ι → LB X}
end Prod
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Prod
open CechPic
variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
variable {L : ι → LB X}
end Prod
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Prod
open CechPic
variable {X Y : Scheme.{0}} {ι : Type} [Fintype ι]
variable {L : ι → LB X}
end Prod
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Inter
open CechPic
variable {X Y Z : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
  {ι κ : Type} [Fintype ι] [Fintype κ]
variable {F G : X.Modules} {L L' : ι → LB X} {M N A B : LB X}
variable (F)
end Inter
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Inter
open CechPic
variable {X Y Z : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
  {ι κ : Type} [Fintype ι] [Fintype κ]
variable {F G : X.Modules} {L L' : ι → LB X} {M N A B : LB X}
variable {k}
section Push
variable [Algebra k Γ(Z, ⊤)] {f : Z ⟶ X}
  (hf : ∀ r : k, f.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Z, ⊤) r)
end Push
end Inter
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Inter
open CechPic
variable {X Y Z : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
  {ι κ : Type} [Fintype ι] [Fintype κ]
variable {F G : X.Modules} {L L' : ι → LB X} {M N A B : LB X}
variable {k}
section Push
variable [Algebra k Γ(Z, ⊤)] {f : Z ⟶ X}
  (hf : ∀ r : k, f.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Z, ⊤) r)
include hf
end Push
end Inter
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
universe v u
namespace GlobalTheory
section Inter
open CechPic
variable {X Y Z : Scheme.{0}} (k : Type v) [Field k] [Algebra k Γ(X, ⊤)]
  {ι κ : Type} [Fintype ι] [Fintype κ]
variable {F G : X.Modules} {L L' : ι → LB X} {M N A B : LB X}
variable {k}
section Push
variable [Algebra k Γ(Z, ⊤)] {f : Z ⟶ X}
  (hf : ∀ r : k, f.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Z, ⊤) r)
include hf
end Push
end Inter
end GlobalTheory
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
namespace GlobalTheory.ArInt
section Curve
variable {X W : Scheme.{0}} [IsIntegral W] (ℓ : ℕ) [Fact ℓ.Prime] [Algebra (ZMod ℓ) Γ(W, ⊤)]
theorem topSelf_pull_nonneg (t : X ⟶ Sp ℤ) [IsProper t] (hd : topologicalKrullDim W = 1)
    {M : LB X} (hM : M.IsLB) (g : W ⟶ X) [IsProper (g ≫ t)]
    (H : ∀ (Z : Scheme.{0}) (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
      [Algebra (ZMod ℓ) Γ(Z, ⊤)], topologicalKrullDim Z = 1 → 0 ≤ topSelfIntersection (ZMod ℓ) (M.pull i) 1) :
    0 ≤ topSelfIntersection (ZMod ℓ) (M.pull g) 1 := by
  have : IsProper g := .of_comp g t
  have hW : IsProper (strHom (ZMod ℓ) W) := isProper_strHom (ZMod ℓ) (g ≫ t)
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (strHom (ZMod ℓ) W)
  have := isNoetherian_of_locallyOfFiniteType_field (strHom (ZMod ℓ) W)
  by_cases hc : ∀ w, g w = g (genericPoint W)
  · exact (topSelf_pull_eq_zero_of_const (ZMod ℓ) hM g _ hc).ge
  push_neg at hc
  obtain ⟨x₀, hx₀⟩ := hc
  let φ : W ⟶ g.image := g.toImage
  have e : φ ≫ g.imageι = g := g.toImage_imageι
  have : IsProper (φ ≫ g.imageι) := by rw [e]; infer_instance
  have : IsProper φ := .of_comp φ g.imageι
  have hne : φ x₀ ≠ φ (genericPoint W) := fun h => hx₀ (by
    rw [← e, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h])
  have : LocallyQuasiFinite φ := ProperCurve.locallyQuasiFinite_of_ne hd φ hne
  have : IsFinite φ := IsFinite.of_isProper_of_locallyQuasiFinite φ
  have hdense : DenseRange φ := g.toImage.denseRange
  have hsurj : Function.Surjective φ := by
    rw [← Set.range_eq_univ, ← φ.isClosedMap.isClosed_range.closure_eq]
    exact hdense.closure_range
  have hgen : φ (genericPoint W) = genericPoint g.image := by
    have h₁ := (genericPoint_spec W).image φ.continuous
    rw [Set.image_univ, hdense.closure_range] at h₁
    exact h₁.eq (genericPoint_spec _)
  have hdZ : topologicalKrullDim g.image = 1 := by
    exact le_antisymm ((PosBaseChange.dim_le_of_isClosedMap φ.isClosedMap hsurj).trans hd.le)
      (one_le_dim (genericPoint_specializes (φ x₀)) fun h => hne (h.symm.trans hgen.symm))
  have hinj := appTop_injective_of_denseRange φ hdense
  have : CharP Γ(W, ⊤) ℓ := charP_of_injective_algebraMap (algebraMap (ZMod ℓ) Γ(W, ⊤)).injective ℓ
  have : CharP Γ(g.image, ⊤) ℓ := φ.appTop.hom.charP hinj ℓ
  letI : Algebra (ZMod ℓ) Γ(g.image, ⊤) := ZMod.algebra _ ℓ
  have hf (r : ZMod ℓ) : φ.appTop (algebraMap (ZMod ℓ) Γ(g.image, ⊤) r) = algebraMap (ZMod ℓ) Γ(W, ⊤) r :=
    RingHom.congr_fun (RingHom.ext_zmod (φ.appTop.hom.comp (algebraMap (ZMod ℓ) Γ(g.image, ⊤)))
      (algebraMap (ZMod ℓ) Γ(W, ⊤))) r
  have : IsProper (g.imageι ≫ t) := inferInstance
  have hZ : IsProper (strHom (ZMod ℓ) g.image) := isProper_strHom (ZMod ℓ) (g.imageι ≫ t)
  have hproj : IsProjOver (strHom (ZMod ℓ) g.image) := ProperCurve.isProjOver_of_isProper _ hdZ
  have hN := pull_isLB hM g.imageι
  have h₁ := GlobalTheory.ProjFin.interNumOn_eq_residueDegree_mul (ZMod ℓ) g.image W φ hproj hdZ hgen (M.pull g.imageι) hN
  have h₂ := interNumOn_eq_interNum_pull (k := ZMod ℓ) (L := ![M.pull g.imageι]) hf
    (fun i => by fin_cases i; exact hN)
  have h₃ : topSelfIntersection (ZMod ℓ) (M.pull g) 1 =
      interNum (ZMod ℓ) (structureModule W) fun i => (![M.pull g.imageι] i).pull φ := by
    refine interNum_congr_cls _ _ (fun _ => pull_isLB hM g) (fun i => by fin_cases i; exact pull_isLB hN φ) fun i => ?_
    fin_cases i
    refine (cls_pull hM g _).trans ?_
    refine Eq.trans ?_ (cls_pull hN φ _).symm
    exact (congrArg (fun f => pull f (cls M hM)) e.symm).trans (pull_comp φ g.imageι _)
  have h₄ : interNum (ZMod ℓ) (structureModule g.image) ![M.pull g.imageι] =
      topSelfIntersection (ZMod ℓ) (M.pull g.imageι) 1 := by
    refine congrArg _ (funext fun j => ?_)
    fin_cases j
    rfl
  rw [h₃, ← h₂, h₁, h₄]
  exact mul_nonneg (Int.natCast_nonneg _) (H _ g.imageι hdZ)
end Curve
end GlobalTheory.ArInt
end
end
section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
namespace GlobalTheory.ArInt
theorem nefFib_pull : ∀ (k : Type) [CommRing k] [Module.Finite ℤ k] (X Y : Scheme.{0}) (p : X ⟶ Sp k)
    (q : Y ⟶ Sp k), IsProjOver p → IsProjOver q → ∀ (π : Y ⟶ X) (hπ : π ≫ p = q) (L : HermLB p),
    ArInt.NefFib L → ArInt.NefFib (L.pull π hπ) := by
  intro k _ _ X Y p q hp hq π hπ L hL
  refine nefFib_of_primeField k Y q _ fun W i _ _ ℓ _ _ hd => ?_
  obtain ⟨N, j, _, hj⟩ := hp
  obtain ⟨N', j', _, hj'⟩ := hq
  have := isProper_str k N
  have := isProper_str k N'
  have : IsProper p := hj ▸ inferInstance
  have : IsProper q := hj' ▸ inferInstance
  have : IsFinite (spMap (Int.castRingHom k)) := by
    rw [spMap, IsFinite.SpecMap_iff]
    exact (RingHom.finite_algebraMap (A := ℤ) (B := k)).2 inferInstance
  have hp' : IsProper (π ≫ p) := by rw [hπ]; infer_instance
  have : IsProper π := .of_comp π p
  have hg : IsProper ((i ≫ π) ≫ p ≫ spMap (Int.castRingHom k)) := inferInstance
  have h := topSelf_pull_nonneg ℓ (p ≫ spMap (Int.castRingHom k)) hd L.isLB (i ≫ π)
    fun Z i' _ _ _ hd' => hL Z i' (ZMod ℓ) hd'
  have e : cls ((L.pull π hπ).B.pull i) (pull_isLB (L.pull π hπ).isLB i) =
      cls (L.B.pull (i ≫ π)) (pull_isLB L.isLB _) := by
    refine (cls_pull (L.pull π hπ).isLB i _).trans ?_
    refine Eq.trans ?_ (cls_pull L.isLB (i ≫ π) _).symm
    exact (pull_comp i π (cls L.B L.isLB)).symm
  rwa [topSelf_congr (ZMod ℓ) (pull_isLB (L.pull π hπ).isLB i) (pull_isLB L.isLB _)
    ((cls_eq_iff _ _).1 e)]
end GlobalTheory.ArInt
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
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
set_option maxHeartbeats 1000000
theorem solution : ∀ (k : Type) [CommRing k] [Module.Finite ℤ k] (X Y : Scheme.{0}) (p : X ⟶ Sp k) (q : Y ⟶ Sp k), IsProjOver p → IsProjOver q → ∀ (π : Y ⟶ X) (hπ : π ≫ p = q) (L : HermLB p), ArInt.NefFib L → ArInt.NefFib (L.pull π hπ) := by
  first | exact @GlobalTheory.ArInt.nefFib_pull | exact GlobalTheory.ArInt.nefFib_pull | (intros; apply GlobalTheory.ArInt.nefFib_pull <;> assumption)
