-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P04_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:13:15.026827+00:00
-- url     : https://prove2.me/submissions/e7c661c3-5378-420f-9ce7-f7fd89632efe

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_90_p0 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41867171 41867171) (.lf 43735196 49213585)) (.spT (.lf 41838555 41838555) (.lf 43735196 49192230))) (.spT (.lf 41796996 41796996) (.lf 43713852 49128207))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_90_p1 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 41744084 41744084) (.lf 43692507 49064152)) (.spT (.lf 41693960 41693960) (.lf 43671173 49000149))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_90_p2 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41646553 41646553) (.lf 43671089 48935959)) (.spT (.lf 41601793 41601793) (.lf 43649776 48872019))) (.spC (.spT (.lf 41559615 41559615) (.lf 43628473 48808120)) (.spT (.lf 41519955 41519955) (.lf 43628473 48765514)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_90_p3 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41482751 41482751) (.lf 43628629 48701782)) (.spT (.lf 41447946 41447946) (.lf 43628629 48659175))) (.spC (.spT (.lf 41415482 41415482) (.lf 43607336 48595308)) (.spT (.lf 41385305 41385305) (.lf 43607336 48552723)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_90_p4 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41357363 41357363) (.lf 43628629 48531461)) (.spT (.lf 41331606 41331606) (.lf 43628629 48488855))) (.spC (.spT (.lf 41307985 41307985) (.lf 43628629 48446249)) (.spT (.lf 41286454 41286454) (.lf 43628629 48403643)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_90_p5 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41266969 41266969) (.lf 43649662 48382308)) (.spT (.lf 41249485 41249485) (.lf 43670975 48360995))) (.spC (.spT (.lf 41233961 41233961) (.lf 43670954 48318368)) (.spT (.lf 41220357 41220357) (.lf 43692288 48297034)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_90_p6 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41208635 41208635) (.lf 43713643 48275721)) (.spT (.lf 41198757 41198757) (.lf 43734988 48254376))) (.spC (.spT (.lf 41190688 41190688) (.lf 43756353 48254376)) (.spT (.lf 41184392 41184392) (.lf 43777719 48233011)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_90_p7 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41179837 41179837) (.lf 43798970 48211603)) (.spT (.lf 41176990 41176990) (.lf 43820366 48190207))) (.spC (.spT (.lf 41175821 41175821) (.lf 43841763 48190196)) (.spT (.lf 41176298 41176298) (.lf 43884598 48190196)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_90_p8 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41178394 41178394) (.lf 43906058 48168758)) (.spT (.lf 41182081 41182081) (.lf 43948956 48168758))) (.spC (.spT (.lf 41187331 41187331) (.lf 43970405 48168758)) (.spT (.lf 41194118 41194118) (.lf 44013365 48168758)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_90 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41867171 41867171) (.lf 43735196 49213585)) (.spT (.lf 41838555 41838555) (.lf 43735196 49192230))) (.spT (.lf 41796996 41796996) (.lf 43713852 49128207))) (.spC (.spT (.lf 41744084 41744084) (.lf 43692507 49064152)) (.spT (.lf 41693960 41693960) (.lf 43671173 49000149)))) (.spC (.spC (.spT (.lf 41646553 41646553) (.lf 43671089 48935959)) (.spT (.lf 41601793 41601793) (.lf 43649776 48872019))) (.spC (.spT (.lf 41559615 41559615) (.lf 43628473 48808120)) (.spT (.lf 41519955 41519955) (.lf 43628473 48765514))))) (.spC (.spC (.spC (.spT (.lf 41482751 41482751) (.lf 43628629 48701782)) (.spT (.lf 41447946 41447946) (.lf 43628629 48659175))) (.spC (.spT (.lf 41415482 41415482) (.lf 43607336 48595308)) (.spT (.lf 41385305 41385305) (.lf 43607336 48552723)))) (.spC (.spC (.spT (.lf 41357363 41357363) (.lf 43628629 48531461)) (.spT (.lf 41331606 41331606) (.lf 43628629 48488855))) (.spC (.spT (.lf 41307985 41307985) (.lf 43628629 48446249)) (.spT (.lf 41286454 41286454) (.lf 43628629 48403643)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41266969 41266969) (.lf 43649662 48382308)) (.spT (.lf 41249485 41249485) (.lf 43670975 48360995))) (.spC (.spT (.lf 41233961 41233961) (.lf 43670954 48318368)) (.spT (.lf 41220357 41220357) (.lf 43692288 48297034)))) (.spC (.spC (.spT (.lf 41208635 41208635) (.lf 43713643 48275721)) (.spT (.lf 41198757 41198757) (.lf 43734988 48254376))) (.spC (.spT (.lf 41190688 41190688) (.lf 43756353 48254376)) (.spT (.lf 41184392 41184392) (.lf 43777719 48233011))))) (.spC (.spC (.spC (.spT (.lf 41179837 41179837) (.lf 43798970 48211603)) (.spT (.lf 41176990 41176990) (.lf 43820366 48190207))) (.spC (.spT (.lf 41175821 41175821) (.lf 43841763 48190196)) (.spT (.lf 41176298 41176298) (.lf 43884598 48190196)))) (.spC (.spC (.spT (.lf 41178394 41178394) (.lf 43906058 48168758)) (.spT (.lf 41182081 41182081) (.lf 43948956 48168758))) (.spC (.spT (.lf 41187331 41187331) (.lf 43970405 48168758)) (.spT (.lf 41194118 41194118) (.lf 44013365 48168758))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B3_sub_90_p0 c4_B3_sub_90_p1) c4_B3_sub_90_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B3_sub_90_p3 c4_B3_sub_90_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B3_sub_90_p5 c4_B3_sub_90_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B3_sub_90_p7 c4_B3_sub_90_p8)))

private theorem c4_B3_sub_91_p0 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68786184 68786184) (.lf 73517351 82919599)) (.spT (.lf 68759595 68759595) (.lf 73625147 82847734))) (.spC (.spT (.lf 68747547 68747547) (.lf 73697082 82811767)) (.spT (.lf 68749345 68749345) (.lf 73805089 82739762)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_91_p1 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68764349 68764349) (.lf 73913063 82739638)) (.spT (.lf 68791971 68791971) (.lf 74057565 82703513))) (.spC (.spT (.lf 68831666 68831666) (.lf 74202351 82739709)) (.spT (.lf 68882934 68882934) (.lf 74347419 82739709)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_91_p2 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68945311 68945311) (.lf 74490685 82774014)) (.spT (.lf 69018369 69018369) (.lf 74672725 82810421))) (.spC (.spT (.lf 69101711 69101711) (.lf 74855747 82846919)) (.spT (.lf 69194970 69194970) (.lf 75038768 82920127)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_91_p3 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69297807 69297807) (.lf 75257931 83029439)) (.spT (.lf 69409906 69409906) (.lf 75441936 83103041))) (.spC (.spT (.lf 69530977 69530977) (.lf 75700192 83213876)) (.spT (.lf 69660748 69660748) (.lf 75885278 83324928)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_91 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 68786184 68786184) (.lf 73517351 82919599)) (.spT (.lf 68759595 68759595) (.lf 73625147 82847734))) (.spC (.spT (.lf 68747547 68747547) (.lf 73697082 82811767)) (.spT (.lf 68749345 68749345) (.lf 73805089 82739762)))) (.spC (.spC (.spT (.lf 68764349 68764349) (.lf 73913063 82739638)) (.spT (.lf 68791971 68791971) (.lf 74057565 82703513))) (.spC (.spT (.lf 68831666 68831666) (.lf 74202351 82739709)) (.spT (.lf 68882934 68882934) (.lf 74347419 82739709))))) (.spC (.spC (.spC (.spT (.lf 68945311 68945311) (.lf 74490685 82774014)) (.spT (.lf 69018369 69018369) (.lf 74672725 82810421))) (.spC (.spT (.lf 69101711 69101711) (.lf 74855747 82846919)) (.spT (.lf 69194970 69194970) (.lf 75038768 82920127)))) (.spC (.spC (.spT (.lf 69297807 69297807) (.lf 75257931 83029439)) (.spT (.lf 69409906 69409906) (.lf 75441936 83103041))) (.spC (.spT (.lf 69530977 69530977) (.lf 75700192 83213876)) (.spT (.lf 69660748 69660748) (.lf 75885278 83324928)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B3_sub_91_p0 c4_B3_sub_91_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B3_sub_91_p2 c4_B3_sub_91_p3))

private theorem c4_B3_sub_92_p0 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 113211313 127805186) (.lf 113211313 127805186)) (.lf 132945396 150655176)) (.spT (.spC (.lf 113765185 128345338) (.lf 113765185 128345338)) (.lf 133595813 150785260))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_92_p1 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 114433748 128474399) (.lf 114433748 128474399)) (.lf 134380915 151046193)) (.spT (.spC (.lf 115106228 128736605) (.lf 115106228 128736605)) (.lf 167986749 167986749))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_92_p2 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 115889914 128444029) (.lf 115889914 128444029)) (.lf 168841110 168841110)) (.spT (.spC (.lf 116684458 128816829) (.lf 116684458 128816829)) (.lf 169776568 169776568))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_92_p3 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 117600887 130249446) (.lf 117600887 130249446)) (.lf 170788188 170788188)) (.spT (.lf 117434983 129660856) (.lf 139182202 153582796))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_92 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 113211313 127805186) (.lf 113211313 127805186)) (.lf 132945396 150655176)) (.spT (.spC (.lf 113765185 128345338) (.lf 113765185 128345338)) (.lf 133595813 150785260))) (.spC (.spT (.spC (.lf 114433748 128474399) (.lf 114433748 128474399)) (.lf 134380915 151046193)) (.spT (.spC (.lf 115106228 128736605) (.lf 115106228 128736605)) (.lf 167986749 167986749)))) (.spC (.spC (.spT (.spC (.lf 115889914 128444029) (.lf 115889914 128444029)) (.lf 168841110 168841110)) (.spT (.spC (.lf 116684458 128816829) (.lf 116684458 128816829)) (.lf 169776568 169776568))) (.spC (.spT (.spC (.lf 117600887 130249446) (.lf 117600887 130249446)) (.lf 170788188 170788188)) (.spT (.lf 117434983 129660856) (.lf 139182202 153582796))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B3_sub_92_p0 c4_B3_sub_92_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B3_sub_92_p2 c4_B3_sub_92_p3))

private theorem c4_B3_sub_93_p0 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 211359407 241244555) (.lf 211773026 241864984)) (.lf 290207480 333045037)) (.spT (.spC (.lf 214059319 242342735) (.lf 214688289 242971704)) (.lf 294202470 334413013))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_93_p1 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 213223590 213223590) (.lf 217308768 244075866)) (.lf 218054070 244501753)) (.lf 325228310 325228310)) (.spT (.spC (.spT (.lf 215870619 215870619) (.lf 220841235 246226083)) (.lf 221924852 246226083)) (.lf 329757500 329757500))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_93 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 211359407 241244555) (.lf 211773026 241864984)) (.lf 290207480 333045037)) (.spT (.spC (.lf 214059319 242342735) (.lf 214688289 242971704)) (.lf 294202470 334413013))) (.spC (.spT (.spC (.spT (.lf 213223590 213223590) (.lf 217308768 244075866)) (.lf 218054070 244501753)) (.lf 325228310 325228310)) (.spT (.spC (.spT (.lf 215870619 215870619) (.lf 220841235 246226083)) (.lf 221924852 246226083)) (.lf 329757500 329757500)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B3_sub_93_p0 c4_B3_sub_93_p1)

private theorem c4_B3_sub_94_p0 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 366620904 423788601) (.lf 404547205 469616214)) (.spT (.lf 372216792 426879100) (.lf 410721977 472604007))) (.spC (.lf 559019804 654601191) (.lf 559019804 654601191))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_94_p1 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 378671636 429836177) (.lf 417844564 476354029)) (.spT (.lf 385380386 433947214) (.lf 425247322 481289201))) (.spC (.lf 578449489 665449744) (.lf 578449489 665449744))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_94 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 366620904 423788601) (.lf 404547205 469616214)) (.spT (.lf 372216792 426879100) (.lf 410721977 472604007))) (.spC (.lf 559019804 654601191) (.lf 559019804 654601191))) (.spT (.spC (.spT (.lf 378671636 429836177) (.lf 417844564 476354029)) (.spT (.lf 385380386 433947214) (.lf 425247322 481289201))) (.spC (.lf 578449489 665449744) (.lf 578449489 665449744)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B3_sub_94_p0 c4_B3_sub_94_p1)

theorem c4_B3_sub_95 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 704247392 838462477) (.lf 777100570 931046725)) (.spT (.lf 732593265 852225042) (.lf 804909338 943406178))) (.spC (.lf 1071684132 1301744863) (.lf 1071684132 1301744863))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_96 :
    evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1332773461 1661405035) (.lf 1332773461 1661405035)) (.lf 1577684823 2014533046)) (.spT (.lf 1802797150 2354410039) (.lf 2015549609 2686602474))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41867171 41867171) (.lf 43735196 49213585)) (.spT (.lf 41838555 41838555) (.lf 43735196 49192230))) (.spT (.lf 41796996 41796996) (.lf 43713852 49128207))) (.spC (.spT (.lf 41744084 41744084) (.lf 43692507 49064152)) (.spT (.lf 41693960 41693960) (.lf 43671173 49000149)))) (.spC (.spC (.spT (.lf 41646553 41646553) (.lf 43671089 48935959)) (.spT (.lf 41601793 41601793) (.lf 43649776 48872019))) (.spC (.spT (.lf 41559615 41559615) (.lf 43628473 48808120)) (.spT (.lf 41519955 41519955) (.lf 43628473 48765514))))) (.spC (.spC (.spC (.spT (.lf 41482751 41482751) (.lf 43628629 48701782)) (.spT (.lf 41447946 41447946) (.lf 43628629 48659175))) (.spC (.spT (.lf 41415482 41415482) (.lf 43607336 48595308)) (.spT (.lf 41385305 41385305) (.lf 43607336 48552723)))) (.spC (.spC (.spT (.lf 41357363 41357363) (.lf 43628629 48531461)) (.spT (.lf 41331606 41331606) (.lf 43628629 48488855))) (.spC (.spT (.lf 41307985 41307985) (.lf 43628629 48446249)) (.spT (.lf 41286454 41286454) (.lf 43628629 48403643)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41266969 41266969) (.lf 43649662 48382308)) (.spT (.lf 41249485 41249485) (.lf 43670975 48360995))) (.spC (.spT (.lf 41233961 41233961) (.lf 43670954 48318368)) (.spT (.lf 41220357 41220357) (.lf 43692288 48297034)))) (.spC (.spC (.spT (.lf 41208635 41208635) (.lf 43713643 48275721)) (.spT (.lf 41198757 41198757) (.lf 43734988 48254376))) (.spC (.spT (.lf 41190688 41190688) (.lf 43756353 48254376)) (.spT (.lf 41184392 41184392) (.lf 43777719 48233011))))) (.spC (.spC (.spC (.spT (.lf 41179837 41179837) (.lf 43798970 48211603)) (.spT (.lf 41176990 41176990) (.lf 43820366 48190207))) (.spC (.spT (.lf 41175821 41175821) (.lf 43841763 48190196)) (.spT (.lf 41176298 41176298) (.lf 43884598 48190196)))) (.spC (.spC (.spT (.lf 41178394 41178394) (.lf 43906058 48168758)) (.spT (.lf 41182081 41182081) (.lf 43948956 48168758))) (.spC (.spT (.lf 41187331 41187331) (.lf 43970405 48168758)) (.spT (.lf 41194118 41194118) (.lf 44013365 48168758))))))) = true) ∧
    (evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 68786184 68786184) (.lf 73517351 82919599)) (.spT (.lf 68759595 68759595) (.lf 73625147 82847734))) (.spC (.spT (.lf 68747547 68747547) (.lf 73697082 82811767)) (.spT (.lf 68749345 68749345) (.lf 73805089 82739762)))) (.spC (.spC (.spT (.lf 68764349 68764349) (.lf 73913063 82739638)) (.spT (.lf 68791971 68791971) (.lf 74057565 82703513))) (.spC (.spT (.lf 68831666 68831666) (.lf 74202351 82739709)) (.spT (.lf 68882934 68882934) (.lf 74347419 82739709))))) (.spC (.spC (.spC (.spT (.lf 68945311 68945311) (.lf 74490685 82774014)) (.spT (.lf 69018369 69018369) (.lf 74672725 82810421))) (.spC (.spT (.lf 69101711 69101711) (.lf 74855747 82846919)) (.spT (.lf 69194970 69194970) (.lf 75038768 82920127)))) (.spC (.spC (.spT (.lf 69297807 69297807) (.lf 75257931 83029439)) (.spT (.lf 69409906 69409906) (.lf 75441936 83103041))) (.spC (.spT (.lf 69530977 69530977) (.lf 75700192 83213876)) (.spT (.lf 69660748 69660748) (.lf 75885278 83324928)))))) = true) ∧
    (evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 113211313 127805186) (.lf 113211313 127805186)) (.lf 132945396 150655176)) (.spT (.spC (.lf 113765185 128345338) (.lf 113765185 128345338)) (.lf 133595813 150785260))) (.spC (.spT (.spC (.lf 114433748 128474399) (.lf 114433748 128474399)) (.lf 134380915 151046193)) (.spT (.spC (.lf 115106228 128736605) (.lf 115106228 128736605)) (.lf 167986749 167986749)))) (.spC (.spC (.spT (.spC (.lf 115889914 128444029) (.lf 115889914 128444029)) (.lf 168841110 168841110)) (.spT (.spC (.lf 116684458 128816829) (.lf 116684458 128816829)) (.lf 169776568 169776568))) (.spC (.spT (.spC (.lf 117600887 130249446) (.lf 117600887 130249446)) (.lf 170788188 170788188)) (.spT (.lf 117434983 129660856) (.lf 139182202 153582796))))) = true) ∧
    (evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 211359407 241244555) (.lf 211773026 241864984)) (.lf 290207480 333045037)) (.spT (.spC (.lf 214059319 242342735) (.lf 214688289 242971704)) (.lf 294202470 334413013))) (.spC (.spT (.spC (.spT (.lf 213223590 213223590) (.lf 217308768 244075866)) (.lf 218054070 244501753)) (.lf 325228310 325228310)) (.spT (.spC (.spT (.lf 215870619 215870619) (.lf 220841235 246226083)) (.lf 221924852 246226083)) (.lf 329757500 329757500)))) = true) ∧
    (evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 366620904 423788601) (.lf 404547205 469616214)) (.spT (.lf 372216792 426879100) (.lf 410721977 472604007))) (.spC (.lf 559019804 654601191) (.lf 559019804 654601191))) (.spT (.spC (.spT (.lf 378671636 429836177) (.lf 417844564 476354029)) (.spT (.lf 385380386 433947214) (.lf 425247322 481289201))) (.spC (.lf 578449489 665449744) (.lf 578449489 665449744)))) = true) ∧
    (evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 704247392 838462477) (.lf 777100570 931046725)) (.spT (.lf 732593265 852225042) (.lf 804909338 943406178))) (.spC (.lf 1071684132 1301744863) (.lf 1071684132 1301744863))) = true) ∧
    (evalC4Tree fn4_B3_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1332773461 1661405035) (.lf 1332773461 1661405035)) (.lf 1577684823 2014533046)) (.spT (.lf 1802797150 2354410039) (.lf 2015549609 2686602474))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B3_sub_90, c4_B3_sub_91, c4_B3_sub_92, c4_B3_sub_93, c4_B3_sub_94, c4_B3_sub_95, c4_B3_sub_96, c4_B3_bot_s1_3⟩
