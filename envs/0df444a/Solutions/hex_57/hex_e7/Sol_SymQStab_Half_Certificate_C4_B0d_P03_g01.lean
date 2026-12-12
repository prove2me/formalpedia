-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:23:45.751227+00:00
-- url     : https://prove2.me/submissions/4ccc12f7-5c83-401c-bb03-f1a400272fff

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0d_sub_62_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11767359 11767359) (.lf 12804788 13338903)) (.spT (.lf 11744973 11744973) (.lf 12785976 13320091))) (.lf 18317075 18317075)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_62_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11722704 11722704) (.lf 12767301 13300471)) (.spT (.lf 11700553 11700553) (.lf 12736024 13262938))) (.lf 18279258 18279258)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_62_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23565814 23565814) (.lf 25607288 26753557)) (.spT (.lf 23533373 23533373) (.lf 25582269 26716028))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_62_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11678519 11678519) (.lf 12721590 13253324)) (.spT (.lf 11656599 11656599) (.lf 12696646 13222143))) (.lf 18241893 18241893)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_62_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11634794 11634794) (.lf 12680801 13212726)) (.spT (.lf 11613103 11613103) (.lf 12662216 13187947))) (.lf 18204972 18204972)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_62_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23501371 23501371) (.lf 25557286 26692834)) (.spT (.lf 23469802 23469802) (.lf 25532340 26655415))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_62_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11591525 11591525) (.lf 12641498 13167071)) (.spT (.lf 11570058 11570058) (.lf 12622971 13142368))) (.lf 18168490 18168490)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_62_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11548702 11548702) (.lf 12598365 13121693)) (.spT (.lf 11527457 11527457) (.lf 12586037 13103202))) (.lf 18132438 18132438)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_62_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23438659 23438659) (.lf 25497363 26622089)) (.spT (.lf 23407935 23407935) (.lf 25472463 26597190))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_62_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11506320 11506320) (.lf 12557579 13080811)) (.spT (.lf 11485292 11485292) (.lf 12545340 13068572))) (.lf 18096810 18096810)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_62_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11464372 11464372) (.lf 12520831 13039271)) (.spT (.lf 11443558 11443558) (.lf 12502517 13020957))) (.lf 18061600 18061600)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_62_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23377624 23377624) (.lf 25452126 26559220)) (.spT (.lf 23347719 23347719) (.lf 25427222 26546768))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_62 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11767359 11767359) (.lf 12804788 13338903)) (.spT (.lf 11744973 11744973) (.lf 12785976 13320091))) (.lf 18317075 18317075)) (.spT (.spC (.spT (.lf 11722704 11722704) (.lf 12767301 13300471)) (.spT (.lf 11700553 11700553) (.lf 12736024 13262938))) (.lf 18279258 18279258))) (.spC (.spT (.lf 23565814 23565814) (.lf 25607288 26753557)) (.spT (.lf 23533373 23533373) (.lf 25582269 26716028)))) (.spT (.spC (.spT (.spC (.spT (.lf 11678519 11678519) (.lf 12721590 13253324)) (.spT (.lf 11656599 11656599) (.lf 12696646 13222143))) (.lf 18241893 18241893)) (.spT (.spC (.spT (.lf 11634794 11634794) (.lf 12680801 13212726)) (.spT (.lf 11613103 11613103) (.lf 12662216 13187947))) (.lf 18204972 18204972))) (.spC (.spT (.lf 23501371 23501371) (.lf 25557286 26692834)) (.spT (.lf 23469802 23469802) (.lf 25532340 26655415))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11591525 11591525) (.lf 12641498 13167071)) (.spT (.lf 11570058 11570058) (.lf 12622971 13142368))) (.lf 18168490 18168490)) (.spT (.spC (.spT (.lf 11548702 11548702) (.lf 12598365 13121693)) (.spT (.lf 11527457 11527457) (.lf 12586037 13103202))) (.lf 18132438 18132438))) (.spC (.spT (.lf 23438659 23438659) (.lf 25497363 26622089)) (.spT (.lf 23407935 23407935) (.lf 25472463 26597190)))) (.spT (.spC (.spT (.spC (.spT (.lf 11506320 11506320) (.lf 12557579 13080811)) (.spT (.lf 11485292 11485292) (.lf 12545340 13068572))) (.lf 18096810 18096810)) (.spT (.spC (.spT (.lf 11464372 11464372) (.lf 12520831 13039271)) (.spT (.lf 11443558 11443558) (.lf 12502517 13020957))) (.lf 18061600 18061600))) (.spC (.spT (.lf 23377624 23377624) (.lf 25452126 26559220)) (.spT (.lf 23347719 23347719) (.lf 25427222 26546768)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩) (by decide +kernel) c4_B0d_sub_62_p0 c4_B0d_sub_62_p1) c4_B0d_sub_62_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩) (by decide +kernel) c4_B0d_sub_62_p3 c4_B0d_sub_62_p4) c4_B0d_sub_62_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩) (by decide +kernel) c4_B0d_sub_62_p6 c4_B0d_sub_62_p7) c4_B0d_sub_62_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩) (by decide +kernel) c4_B0d_sub_62_p9 c4_B0d_sub_62_p10) c4_B0d_sub_62_p11)))

private theorem c4_B0d_sub_63_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11422851 11422851) (.lf 12482994 12995256)) (.spT (.lf 11402248 11402248) (.lf 12464726 12976988))) (.lf 18026801 18026801)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_63_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11381750 11381750) (.lf 12446399 12958948)) (.spT (.lf 11361356 11361356) (.lf 12428176 12940725))) (.lf 17992407 17992407)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_63_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23318213 23318213) (.lf 25400003 26516084)) (.spT (.lf 23289101 23289101) (.lf 25375174 26491255))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_63_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11341064 11341064) (.lf 12405514 12919823)) (.spT (.lf 11320874 11320874) (.lf 12393388 12901633))) (.lf 17958412 17958412)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_63_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11300786 11300786) (.lf 12369241 12877829)) (.spT (.lf 11280798 11280798) (.lf 12345058 12853646))) (.lf 17924809 17924809)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_63_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23260376 23260376) (.lf 25350466 26458612)) (.spT (.lf 23232033 23232033) (.lf 25325698 26433844))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_63_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11260909 11260909) (.lf 12334984 12839864)) (.spT (.lf 11241120 11241120) (.lf 12310963 12815842))) (.lf 17891593 17891593)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_63_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11221429 11221429) (.lf 12292903 12798067)) (.spT (.lf 11201836 11201836) (.lf 12274930 12780095))) (.lf 17858758 17858758)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_63_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23204066 23204066) (.lf 25301122 26393569)) (.spT (.lf 23176468 23176468) (.lf 25276438 26381227))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_63_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11182339 11182339) (.lf 12258063 12761503)) (.spT (.lf 11162939 11162939) (.lf 12240133 12743573))) (.lf 17826298 17826298)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_63_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11143634 11143634) (.lf 12222276 12720036)) (.spT (.lf 11124423 11124423) (.lf 12204390 12702150))) (.lf 17794208 17794208)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_63_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23149235 23149235) (.lf 25239442 26346141)) (.spT (.lf 23122361 23122361) (.lf 25227130 26321517))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_63 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11422851 11422851) (.lf 12482994 12995256)) (.spT (.lf 11402248 11402248) (.lf 12464726 12976988))) (.lf 18026801 18026801)) (.spT (.spC (.spT (.lf 11381750 11381750) (.lf 12446399 12958948)) (.spT (.lf 11361356 11361356) (.lf 12428176 12940725))) (.lf 17992407 17992407))) (.spC (.spT (.lf 23318213 23318213) (.lf 25400003 26516084)) (.spT (.lf 23289101 23289101) (.lf 25375174 26491255)))) (.spT (.spC (.spT (.spC (.spT (.lf 11341064 11341064) (.lf 12405514 12919823)) (.spT (.lf 11320874 11320874) (.lf 12393388 12901633))) (.lf 17958412 17958412)) (.spT (.spC (.spT (.lf 11300786 11300786) (.lf 12369241 12877829)) (.spT (.lf 11280798 11280798) (.lf 12345058 12853646))) (.lf 17924809 17924809))) (.spC (.spT (.lf 23260376 23260376) (.lf 25350466 26458612)) (.spT (.lf 23232033 23232033) (.lf 25325698 26433844))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11260909 11260909) (.lf 12334984 12839864)) (.spT (.lf 11241120 11241120) (.lf 12310963 12815842))) (.lf 17891593 17891593)) (.spT (.spC (.spT (.lf 11221429 11221429) (.lf 12292903 12798067)) (.spT (.lf 11201836 11201836) (.lf 12274930 12780095))) (.lf 17858758 17858758))) (.spC (.spT (.lf 23204066 23204066) (.lf 25301122 26393569)) (.spT (.lf 23176468 23176468) (.lf 25276438 26381227)))) (.spT (.spC (.spT (.spC (.spT (.lf 11182339 11182339) (.lf 12258063 12761503)) (.spT (.lf 11162939 11162939) (.lf 12240133 12743573))) (.lf 17826298 17826298)) (.spT (.spC (.spT (.lf 11143634 11143634) (.lf 12222276 12720036)) (.spT (.lf 11124423 11124423) (.lf 12204390 12702150))) (.lf 17794208 17794208))) (.spC (.spT (.lf 23149235 23149235) (.lf 25239442 26346141)) (.spT (.lf 23122361 23122361) (.lf 25227130 26321517)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211399579033325419355527184384, 0, true⟩) (by decide +kernel) c4_B0d_sub_63_p0 c4_B0d_sub_63_p1) c4_B0d_sub_63_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211438264659553087489117782016, 0, true⟩) (by decide +kernel) c4_B0d_sub_63_p3 c4_B0d_sub_63_p4) c4_B0d_sub_63_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211476950285780755622708379648, 0, true⟩) (by decide +kernel) c4_B0d_sub_63_p6 c4_B0d_sub_63_p7) c4_B0d_sub_63_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211515635912008423756298977280, 0, true⟩) (by decide +kernel) c4_B0d_sub_63_p9 c4_B0d_sub_63_p10) c4_B0d_sub_63_p11)))

private theorem c4_B0d_sub_64_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11105307 11105307) (.lf 12185187 12682884)) (.spT (.lf 11086284 11086284) (.lf 12167328 12665026))) (.lf 17762482 17762482)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_64_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11067354 11067354) (.lf 12149383 12647402)) (.spT (.lf 11048515 11048515) (.lf 12131577 12623661))) (.lf 17731114 17731114)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_64_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23095840 23095840) (.lf 25214408 26300234)) (.spT (.lf 23069668 23069668) (.lf 25189856 26275683))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_64_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11029768 11029768) (.lf 12116595 12605939)) (.spT (.lf 11011112 11011112) (.lf 12098864 12588208))) (.lf 17700101 17700101)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_64_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10992545 10992545) (.lf 12081270 12568354)) (.spT (.lf 10974068 10974068) (.lf 12057674 12550657))) (.lf 17669435 17669435)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_64_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23043838 23043838) (.lf 25169575 26252821)) (.spT (.lf 23018347 23018347) (.lf 25145019 26228265))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_64_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10955680 10955680) (.lf 12045944 12531926)) (.spT (.lf 10937379 10937379) (.lf 12028299 12514280))) (.lf 17639113 17639113)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_64_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10919166 10919166) (.lf 12008230 12497764)) (.spT (.lf 10901040 10901040) (.lf 11996503 12480174))) (.lf 17609129 17609129)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_64_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22993188 22993188) (.lf 25124556 26204478)) (.spT (.lf 22968358 22968358) (.lf 25099997 26179918))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_64_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10883001 10883001) (.lf 11976394 12464009)) (.spT (.lf 10865046 10865046) (.lf 11958859 12440629))) (.lf 17579479 17579479)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_64_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10847177 10847177) (.lf 11944645 12426655)) (.spT (.lf 10829392 10829392) (.lf 11927165 12409175))) (.lf 17550157 17550157)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_64_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22943851 22943851) (.lf 25083666 26160125)) (.spT (.lf 22919663 22919663) (.lf 25059229 26135689))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_64 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11105307 11105307) (.lf 12185187 12682884)) (.spT (.lf 11086284 11086284) (.lf 12167328 12665026))) (.lf 17762482 17762482)) (.spT (.spC (.spT (.lf 11067354 11067354) (.lf 12149383 12647402)) (.spT (.lf 11048515 11048515) (.lf 12131577 12623661))) (.lf 17731114 17731114))) (.spC (.spT (.lf 23095840 23095840) (.lf 25214408 26300234)) (.spT (.lf 23069668 23069668) (.lf 25189856 26275683)))) (.spT (.spC (.spT (.spC (.spT (.lf 11029768 11029768) (.lf 12116595 12605939)) (.spT (.lf 11011112 11011112) (.lf 12098864 12588208))) (.lf 17700101 17700101)) (.spT (.spC (.spT (.lf 10992545 10992545) (.lf 12081270 12568354)) (.spT (.lf 10974068 10974068) (.lf 12057674 12550657))) (.lf 17669435 17669435))) (.spC (.spT (.lf 23043838 23043838) (.lf 25169575 26252821)) (.spT (.lf 23018347 23018347) (.lf 25145019 26228265))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10955680 10955680) (.lf 12045944 12531926)) (.spT (.lf 10937379 10937379) (.lf 12028299 12514280))) (.lf 17639113 17639113)) (.spT (.spC (.spT (.lf 10919166 10919166) (.lf 12008230 12497764)) (.spT (.lf 10901040 10901040) (.lf 11996503 12480174))) (.lf 17609129 17609129))) (.spC (.spT (.lf 22993188 22993188) (.lf 25124556 26204478)) (.spT (.lf 22968358 22968358) (.lf 25099997 26179918)))) (.spT (.spC (.spT (.spC (.spT (.lf 10883001 10883001) (.lf 11976394 12464009)) (.spT (.lf 10865046 10865046) (.lf 11958859 12440629))) (.lf 17579479 17579479)) (.spT (.spC (.spT (.lf 10847177 10847177) (.lf 11944645 12426655)) (.spT (.lf 10829392 10829392) (.lf 11927165 12409175))) (.lf 17550157 17550157))) (.spC (.spT (.lf 22943851 22943851) (.lf 25083666 26160125)) (.spT (.lf 22919663 22919663) (.lf 25059229 26135689)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211554321538236091889889574912, 0, true⟩) (by decide +kernel) c4_B0d_sub_64_p0 c4_B0d_sub_64_p1) c4_B0d_sub_64_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211593007164463760023480172544, 0, true⟩) (by decide +kernel) c4_B0d_sub_64_p3 c4_B0d_sub_64_p4) c4_B0d_sub_64_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211631692790691428157070770176, 0, true⟩) (by decide +kernel) c4_B0d_sub_64_p6 c4_B0d_sub_64_p7) c4_B0d_sub_64_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211670378416919096290661367808, 0, true⟩) (by decide +kernel) c4_B0d_sub_64_p9 c4_B0d_sub_64_p10) c4_B0d_sub_64_p11)))

private theorem c4_B0d_sub_65_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10811691 10811691) (.lf 11907641 12389731)) (.spT (.lf 10794074 10794074) (.lf 11896029 12372313))) (.lf 17140084 17849194)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_65_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10776539 10776539) (.lf 11878725 12353982)) (.spT (.lf 10759085 10759085) (.lf 11861341 12336598))) (.lf 17163447 17865284)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_65_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22895789 22895789) (.lf 25039410 26111037)) (.spT (.lf 22872224 22872224) (.lf 25014970 26086596))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_65_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10741714 10741714) (.lf 11843625 12323206)) (.spT (.lf 10724423 10724423) (.lf 11832059 12305856))) (.lf 17129443 17829372)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_65_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10707213 10707213) (.lf 11815291 12289309)) (.spT (.lf 10690082 10690082) (.lf 11798017 12272036))) (.lf 17039532 17795662)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_65_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22848965 22848965) (.lf 24990559 26064140)) (.spT (.lf 22826007 22826007) (.lf 24978368 26039759))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_65_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10673031 10673031) (.lf 11780944 12253243)) (.spT (.lf 10656059 10656059) (.lf 11763712 12236011))) (.lf 17054567 17752010)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_65_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10639164 10639164) (.lf 11752379 12219164)) (.spT (.lf 10622348 10622348) (.lf 11735181 12201965))) (.lf 17021516 17718740)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_65_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22803345 22803345) (.lf 24957691 26021110)) (.spT (.lf 22780976 22780976) (.lf 24933294 25996713))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_65_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10605608 10605608) (.lf 11718005 12185456)) (.spT (.lf 10588945 10588945) (.lf 11706561 12168291))) (.lf 16988303 17685744)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_65_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10572358 10572358) (.lf 11683830 12152084)) (.spT (.lf 10555847 10555847) (.lf 11672409 12134952))) (.spC (.lf 17011274 17652539) (.lf 17011274 17652539))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_65_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22758895 22758895) (.lf 24921167 25984089)) (.spT (.lf 22737098 22737098) (.lf 24908993 25959740))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_65 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10811691 10811691) (.lf 11907641 12389731)) (.spT (.lf 10794074 10794074) (.lf 11896029 12372313))) (.lf 17140084 17849194)) (.spT (.spC (.spT (.lf 10776539 10776539) (.lf 11878725 12353982)) (.spT (.lf 10759085 10759085) (.lf 11861341 12336598))) (.lf 17163447 17865284))) (.spC (.spT (.lf 22895789 22895789) (.lf 25039410 26111037)) (.spT (.lf 22872224 22872224) (.lf 25014970 26086596)))) (.spT (.spC (.spT (.spC (.spT (.lf 10741714 10741714) (.lf 11843625 12323206)) (.spT (.lf 10724423 10724423) (.lf 11832059 12305856))) (.lf 17129443 17829372)) (.spT (.spC (.spT (.lf 10707213 10707213) (.lf 11815291 12289309)) (.spT (.lf 10690082 10690082) (.lf 11798017 12272036))) (.lf 17039532 17795662))) (.spC (.spT (.lf 22848965 22848965) (.lf 24990559 26064140)) (.spT (.lf 22826007 22826007) (.lf 24978368 26039759))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10673031 10673031) (.lf 11780944 12253243)) (.spT (.lf 10656059 10656059) (.lf 11763712 12236011))) (.lf 17054567 17752010)) (.spT (.spC (.spT (.lf 10639164 10639164) (.lf 11752379 12219164)) (.spT (.lf 10622348 10622348) (.lf 11735181 12201965))) (.lf 17021516 17718740))) (.spC (.spT (.lf 22803345 22803345) (.lf 24957691 26021110)) (.spT (.lf 22780976 22780976) (.lf 24933294 25996713)))) (.spT (.spC (.spT (.spC (.spT (.lf 10605608 10605608) (.lf 11718005 12185456)) (.spT (.lf 10588945 10588945) (.lf 11706561 12168291))) (.lf 16988303 17685744)) (.spT (.spC (.spT (.lf 10572358 10572358) (.lf 11683830 12152084)) (.spT (.lf 10555847 10555847) (.lf 11672409 12134952))) (.spC (.lf 17011274 17652539) (.lf 17011274 17652539)))) (.spC (.spT (.lf 22758895 22758895) (.lf 24921167 25984089)) (.spT (.lf 22737098 22737098) (.lf 24908993 25959740)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211709064043146764424251965440, 0, true⟩) (by decide +kernel) c4_B0d_sub_65_p0 c4_B0d_sub_65_p1) c4_B0d_sub_65_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211747749669374432557842563072, 0, true⟩) (by decide +kernel) c4_B0d_sub_65_p3 c4_B0d_sub_65_p4) c4_B0d_sub_65_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211786435295602100691433160704, 0, true⟩) (by decide +kernel) c4_B0d_sub_65_p6 c4_B0d_sub_65_p7) c4_B0d_sub_65_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211825120921829768825023758336, 0, true⟩) (by decide +kernel) c4_B0d_sub_65_p9 c4_B0d_sub_65_p10) c4_B0d_sub_65_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11767359 11767359) (.lf 12804788 13338903)) (.spT (.lf 11744973 11744973) (.lf 12785976 13320091))) (.lf 18317075 18317075)) (.spT (.spC (.spT (.lf 11722704 11722704) (.lf 12767301 13300471)) (.spT (.lf 11700553 11700553) (.lf 12736024 13262938))) (.lf 18279258 18279258))) (.spC (.spT (.lf 23565814 23565814) (.lf 25607288 26753557)) (.spT (.lf 23533373 23533373) (.lf 25582269 26716028)))) (.spT (.spC (.spT (.spC (.spT (.lf 11678519 11678519) (.lf 12721590 13253324)) (.spT (.lf 11656599 11656599) (.lf 12696646 13222143))) (.lf 18241893 18241893)) (.spT (.spC (.spT (.lf 11634794 11634794) (.lf 12680801 13212726)) (.spT (.lf 11613103 11613103) (.lf 12662216 13187947))) (.lf 18204972 18204972))) (.spC (.spT (.lf 23501371 23501371) (.lf 25557286 26692834)) (.spT (.lf 23469802 23469802) (.lf 25532340 26655415))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11591525 11591525) (.lf 12641498 13167071)) (.spT (.lf 11570058 11570058) (.lf 12622971 13142368))) (.lf 18168490 18168490)) (.spT (.spC (.spT (.lf 11548702 11548702) (.lf 12598365 13121693)) (.spT (.lf 11527457 11527457) (.lf 12586037 13103202))) (.lf 18132438 18132438))) (.spC (.spT (.lf 23438659 23438659) (.lf 25497363 26622089)) (.spT (.lf 23407935 23407935) (.lf 25472463 26597190)))) (.spT (.spC (.spT (.spC (.spT (.lf 11506320 11506320) (.lf 12557579 13080811)) (.spT (.lf 11485292 11485292) (.lf 12545340 13068572))) (.lf 18096810 18096810)) (.spT (.spC (.spT (.lf 11464372 11464372) (.lf 12520831 13039271)) (.spT (.lf 11443558 11443558) (.lf 12502517 13020957))) (.lf 18061600 18061600))) (.spC (.spT (.lf 23377624 23377624) (.lf 25452126 26559220)) (.spT (.lf 23347719 23347719) (.lf 25427222 26546768)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11422851 11422851) (.lf 12482994 12995256)) (.spT (.lf 11402248 11402248) (.lf 12464726 12976988))) (.lf 18026801 18026801)) (.spT (.spC (.spT (.lf 11381750 11381750) (.lf 12446399 12958948)) (.spT (.lf 11361356 11361356) (.lf 12428176 12940725))) (.lf 17992407 17992407))) (.spC (.spT (.lf 23318213 23318213) (.lf 25400003 26516084)) (.spT (.lf 23289101 23289101) (.lf 25375174 26491255)))) (.spT (.spC (.spT (.spC (.spT (.lf 11341064 11341064) (.lf 12405514 12919823)) (.spT (.lf 11320874 11320874) (.lf 12393388 12901633))) (.lf 17958412 17958412)) (.spT (.spC (.spT (.lf 11300786 11300786) (.lf 12369241 12877829)) (.spT (.lf 11280798 11280798) (.lf 12345058 12853646))) (.lf 17924809 17924809))) (.spC (.spT (.lf 23260376 23260376) (.lf 25350466 26458612)) (.spT (.lf 23232033 23232033) (.lf 25325698 26433844))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11260909 11260909) (.lf 12334984 12839864)) (.spT (.lf 11241120 11241120) (.lf 12310963 12815842))) (.lf 17891593 17891593)) (.spT (.spC (.spT (.lf 11221429 11221429) (.lf 12292903 12798067)) (.spT (.lf 11201836 11201836) (.lf 12274930 12780095))) (.lf 17858758 17858758))) (.spC (.spT (.lf 23204066 23204066) (.lf 25301122 26393569)) (.spT (.lf 23176468 23176468) (.lf 25276438 26381227)))) (.spT (.spC (.spT (.spC (.spT (.lf 11182339 11182339) (.lf 12258063 12761503)) (.spT (.lf 11162939 11162939) (.lf 12240133 12743573))) (.lf 17826298 17826298)) (.spT (.spC (.spT (.lf 11143634 11143634) (.lf 12222276 12720036)) (.spT (.lf 11124423 11124423) (.lf 12204390 12702150))) (.lf 17794208 17794208))) (.spC (.spT (.lf 23149235 23149235) (.lf 25239442 26346141)) (.spT (.lf 23122361 23122361) (.lf 25227130 26321517)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11105307 11105307) (.lf 12185187 12682884)) (.spT (.lf 11086284 11086284) (.lf 12167328 12665026))) (.lf 17762482 17762482)) (.spT (.spC (.spT (.lf 11067354 11067354) (.lf 12149383 12647402)) (.spT (.lf 11048515 11048515) (.lf 12131577 12623661))) (.lf 17731114 17731114))) (.spC (.spT (.lf 23095840 23095840) (.lf 25214408 26300234)) (.spT (.lf 23069668 23069668) (.lf 25189856 26275683)))) (.spT (.spC (.spT (.spC (.spT (.lf 11029768 11029768) (.lf 12116595 12605939)) (.spT (.lf 11011112 11011112) (.lf 12098864 12588208))) (.lf 17700101 17700101)) (.spT (.spC (.spT (.lf 10992545 10992545) (.lf 12081270 12568354)) (.spT (.lf 10974068 10974068) (.lf 12057674 12550657))) (.lf 17669435 17669435))) (.spC (.spT (.lf 23043838 23043838) (.lf 25169575 26252821)) (.spT (.lf 23018347 23018347) (.lf 25145019 26228265))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10955680 10955680) (.lf 12045944 12531926)) (.spT (.lf 10937379 10937379) (.lf 12028299 12514280))) (.lf 17639113 17639113)) (.spT (.spC (.spT (.lf 10919166 10919166) (.lf 12008230 12497764)) (.spT (.lf 10901040 10901040) (.lf 11996503 12480174))) (.lf 17609129 17609129))) (.spC (.spT (.lf 22993188 22993188) (.lf 25124556 26204478)) (.spT (.lf 22968358 22968358) (.lf 25099997 26179918)))) (.spT (.spC (.spT (.spC (.spT (.lf 10883001 10883001) (.lf 11976394 12464009)) (.spT (.lf 10865046 10865046) (.lf 11958859 12440629))) (.lf 17579479 17579479)) (.spT (.spC (.spT (.lf 10847177 10847177) (.lf 11944645 12426655)) (.spT (.lf 10829392 10829392) (.lf 11927165 12409175))) (.lf 17550157 17550157))) (.spC (.spT (.lf 22943851 22943851) (.lf 25083666 26160125)) (.spT (.lf 22919663 22919663) (.lf 25059229 26135689)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10811691 10811691) (.lf 11907641 12389731)) (.spT (.lf 10794074 10794074) (.lf 11896029 12372313))) (.lf 17140084 17849194)) (.spT (.spC (.spT (.lf 10776539 10776539) (.lf 11878725 12353982)) (.spT (.lf 10759085 10759085) (.lf 11861341 12336598))) (.lf 17163447 17865284))) (.spC (.spT (.lf 22895789 22895789) (.lf 25039410 26111037)) (.spT (.lf 22872224 22872224) (.lf 25014970 26086596)))) (.spT (.spC (.spT (.spC (.spT (.lf 10741714 10741714) (.lf 11843625 12323206)) (.spT (.lf 10724423 10724423) (.lf 11832059 12305856))) (.lf 17129443 17829372)) (.spT (.spC (.spT (.lf 10707213 10707213) (.lf 11815291 12289309)) (.spT (.lf 10690082 10690082) (.lf 11798017 12272036))) (.lf 17039532 17795662))) (.spC (.spT (.lf 22848965 22848965) (.lf 24990559 26064140)) (.spT (.lf 22826007 22826007) (.lf 24978368 26039759))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10673031 10673031) (.lf 11780944 12253243)) (.spT (.lf 10656059 10656059) (.lf 11763712 12236011))) (.lf 17054567 17752010)) (.spT (.spC (.spT (.lf 10639164 10639164) (.lf 11752379 12219164)) (.spT (.lf 10622348 10622348) (.lf 11735181 12201965))) (.lf 17021516 17718740))) (.spC (.spT (.lf 22803345 22803345) (.lf 24957691 26021110)) (.spT (.lf 22780976 22780976) (.lf 24933294 25996713)))) (.spT (.spC (.spT (.spC (.spT (.lf 10605608 10605608) (.lf 11718005 12185456)) (.spT (.lf 10588945 10588945) (.lf 11706561 12168291))) (.lf 16988303 17685744)) (.spT (.spC (.spT (.lf 10572358 10572358) (.lf 11683830 12152084)) (.spT (.lf 10555847 10555847) (.lf 11672409 12134952))) (.spC (.lf 17011274 17652539) (.lf 17011274 17652539)))) (.spC (.spT (.lf 22758895 22758895) (.lf 24921167 25984089)) (.spT (.lf 22737098 22737098) (.lf 24908993 25959740)))))) = true) :=
  ⟨c4_B0d_sub_62, c4_B0d_sub_63, c4_B0d_sub_64, c4_B0d_sub_65⟩
